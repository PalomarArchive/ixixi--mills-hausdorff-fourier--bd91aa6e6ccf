module

public import MillsRigidity.SeveralVariables
public import MillsRigidity.Pruning
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-! A weighted pruning argument for real bases above one. A convergent
sum over poor parents suffices, with no uniform local density hypothesis. -/
@[expose] public noncomputable section
open Real Filter Finset MillsRigidity
open scoped Topology Classical
namespace MillsMeasure.Prune

def pool (c : ℝ) (p : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊2 * (p:ℝ)^c⌋₊).filter fun q =>
    (p:ℝ)^c ≤ q ∧ (q:ℝ)+1 < (p+1:ℝ)^c

theorem member {c : ℝ} {p q : ℕ} (hq : q ∈ pool c p) :
    q.Prime ∧ (p:ℝ)^c ≤ q ∧ (q:ℝ) ≤ 2*(p:ℝ)^c ∧ (q:ℝ)+1 < (p+1:ℝ)^c := by
  obtain ⟨ha,hb,hd⟩ := mem_filter.mp hq
  obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp ha
  exact ⟨hpr,hb,(Nat.le_floor_iff (by positivity)).mp hl,hd⟩

theorem pool_bound {c B : ℝ} {p : ℕ} (hp : 1 < (p:ℝ)) (hb : 0 < B) (hg : Good c B p) :
    (p:ℝ)^(c-1) ≤ 8*B*log p*(pool c p).card := by
  obtain ⟨S,hS,hs⟩ := hg
  have hi : S ⊆ pool c p := by
    intro q hq
    obtain ⟨ha,hl,hr,hd⟩ := hs q hq
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hr,ha⟩,hl,hd⟩
  exact hS.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi))
    (by have := log_pos hp; positivity))

theorem disjoint {c : ℝ} (hc : 1 < c) {p r : ℕ} (hp : p < r) :
    Disjoint (pool c p) (pool c r) := by
  apply Finset.disjoint_left.mpr
  intro q hq hr
  have hh := rpow_le_rpow (by positivity : (0:ℝ) ≤ p+1)
    (by exact_mod_cast hp : (p+1:ℝ) ≤ r) (by linarith : 0 ≤ c)
  linarith [(member hq).2.2.2,(member hr).2.1]

def lost (c B : ℝ) : ℕ → ℕ → Prop
  | 0, _ => False
  | n+1, p => ¬Good c B p ∨ (pool c p).card ≤ 2 * ((pool c p).filter (lost c B n)).card

theorem mono (c : ℝ) {B : ℝ} {m n : ℕ} (hm : m ≤ n) {p : ℕ} (hp : lost c B m p) :
    lost c B n p := by
  have step (i : ℕ) : ∀ q, lost c B i q → lost c B (i+1) q := by
    induction i with
    | zero => simp [lost]
    | succ i ih =>
      intro q
      rw [lost, lost]
      rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (h.trans (Nat.mul_le_mul_left 2 (card_le_card
          (fun r h => mem_filter.mpr ⟨(mem_filter.mp h).1, ih r (mem_filter.mp h).2⟩))))
  induction hm with
  | refl => exact hp
  | step _ ih => exact step _ _ ih

theorem stabilize (c B : ℝ) (S : Finset ℕ) :
    ∃ n, ∀ p ∈ S, (∃ k, lost c B k p) → lost c B n p := by
  apply Eventually.exists (f := (atTop : Filter ℕ))
  apply S.eventually_all.mpr
  intro p _
  by_cases h : ∃ k, lost c B k p
  · obtain ⟨k,hk⟩ := h
    filter_upwards [eventually_ge_atTop k] with n hn _
    exact mono c hn hk
  · exact Eventually.of_forall fun _ hp => (h hp).elim

def mass (s : ℝ) (p : ℕ) := (p:ℝ)^(-s)

variable {c B s : ℝ}

theorem dominates {a b K : ℝ} (hab : a < b) (hk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * log x * x^a < x^b := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).bound
    (by positivity : 0 < 1/(2*K))
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have xp := zero_lt_one.trans hx1
  simp only [Real.norm_eq_abs,abs_of_pos (log_pos hx1),
    abs_of_pos (Real.rpow_pos_of_pos xp _)] at hx
  field_simp at hx
  have hlt : K*log x < x^(b-a) := by linarith [Real.rpow_pos_of_pos xp (b-a)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos xp a))
  rw [← Real.rpow_add xp, sub_add_cancel]

/-- Once half of the children have failed, their total mass pays for
the parent at least twice over. -/
theorem expand_to {u : ℝ} (hb : 0 < B) (hs : 0 < s) (ha : c*s - u < c-1) :
    ∀ᶠ p : ℕ in atTop, Good c B p → ∀ n, lost c B (n+1) p →
      2 * mass u p ≤ ∑ q ∈ (pool c p).filter (lost c B n), mass s q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (dominates ha
    (by positivity : (0:ℝ) < 32*B * 2^s)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with p hp hp1 hg n hl
  have pp := zero_lt_one.trans hp1
  have lp := log_pos hp1
  let R := (pool c p).filter (lost c B n)
  have h0 : (pool c p).card ≤ 2 * (R.card:ℝ) := by
    rw [lost] at hl
    exact_mod_cast (show (pool c p).card ≤ 2 * R.card from hl.resolve_left (not_not.mpr hg))
  have h1 := (pool_bound hp1 hb hg).trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  have h2 : 2 * mass u p * (2*(p:ℝ)^c)^s ≤ R.card := by
    rw [mass, mul_rpow (by norm_num) (by positivity), ← rpow_mul pp.le,
      show 2 * (p:ℝ)^(-u)*(2^s*(p:ℝ)^(c*s)) = 2*2^s*((p:ℝ)^(c*s)*(p:ℝ)^(-u)) by ring,
      ← rpow_add pp, ← sub_eq_add_neg]
    apply le_of_mul_le_mul_left _ (show 0 < 16*B*log p by positivity)
    linarith
  have h3 : 2 * mass u p ≤ (R.card:ℝ) * (2*(p:ℝ)^c)^(-s) := by
    rw [rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h2
  refine h3.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq => ?_
  have hh := member (mem_filter.mp hq).1
  exact rpow_le_rpow_of_nonpos (by exact_mod_cast hh.1.pos) hh.2.2.1 (by linarith)

theorem expansion (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1) :
    ∀ᶠ p : ℕ in atTop, Good c B p → ∀ n, lost c B (n+1) p →
      2 * mass s p ≤ ∑ q ∈ (pool c p).filter (lost c B n), mass s q :=
  expand_to hb hs (by nlinarith)

def Scarce (c B s : ℝ) : Prop :=
  ∃ D : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬Good c B p) → ∑ p ∈ S, mass s p ≤ D

theorem lost_bound (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1)
    {D : ℝ} (hD : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬Good c B p) → ∑ p ∈ S, mass s p ≤ D) :
    ∃ K : ℕ, ∀ n (S : Finset ℕ), (∀ p ∈ S, K ≤ p ∧ p.Prime ∧ lost c B n p) →
      ∑ p ∈ S, mass s p ≤ 2*D := by
  have hd : 0 ≤ D := by simpa using hD ∅ (by simp)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (expansion hc hb hs ht)
  let K := max M 2
  refine ⟨K,?_⟩
  intro n S hp
  induction n generalizing S with
  | zero =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p he => (hp p he).2.2
    simp [hS,hd]
  | succ n ih =>
    let T := S.filter (Good c B)
    let R (p : ℕ) := (pool c p).filter (lost c B n)
    have hT : T ⊆ S := filter_subset _ _
    have hi := ih (T.biUnion R) (by
      intro q hq
      obtain ⟨p,hp',hr⟩ := mem_biUnion.mp hq
      obtain ⟨hm,hl⟩ := mem_filter.mp hr
      have hu := hp p (hT hp')
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hu.2.1.one_lt.le
      have h2 := (self_le_rpow_of_one_le h1 hc.le).trans (member hm).2.1
      exact ⟨hu.1.trans (by exact_mod_cast h2),(member hm).1,hl⟩)
    have hx : (T : Set ℕ).PairwiseDisjoint R := by
      intro p _ q _ hpq
      rcases hpq.lt_or_gt with h|h
      · exact (disjoint hc h).mono (filter_subset _ _) (filter_subset _ _)
      · exact (disjoint hc h).symm.mono (filter_subset _ _) (filter_subset _ _)
    rw [sum_biUnion hx] at hi
    have hh : 2 * ∑ p ∈ T, mass s p ≤ 2*D := by
      rw [mul_sum]
      refine (sum_le_sum ?_).trans hi
      intro p h
      obtain ⟨hk,_,hl⟩ := hp p (hT h)
      exact hM p (by unfold K at hk;omega) (mem_filter.mp h).2 n hl
    have hu := hD (S \ T) (fun p h => ⟨(hp p (mem_sdiff.mp h).1).2.1, fun hg =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hg⟩)⟩)
    rw [← sum_sdiff hT]
    linarith
private theorem roots (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1)
    (hpoor : Scarce c B s) (N : ℕ) :
    ∃ p ≥ N, p.Prime ∧ ∀ n, ¬lost c B n p := by
  obtain ⟨D,hD⟩ := hpoor
  have hd : 0 ≤ D := by simpa using hD ∅ (by simp)
  obtain ⟨M,hM⟩ := lost_bound hc hb hs ht hD
  let K := max N M
  have bound (n) (S : Finset ℕ) (hp : ∀ p ∈ S, K ≤ p ∧ p.Prime ∧ lost c B n p) :
      ∑ p ∈ S, mass s p ≤ 2*D :=
    hM n S (fun p h => ⟨(le_max_right N M).trans (hp p h).1,(hp p h).2⟩)
  by_contra! hbad
  suffices Summable (fun p : Nat.Primes => (p : ℝ)^(-s)) by
    linarith [Nat.Primes.summable_rpow.mp this]
  apply summable_of_sum_le (c := (∑ p ∈ range K, mass s p) + 2*D) (fun _ => by positivity)
  intro U
  let S := U.image Subtype.val
  obtain ⟨n,hn⟩ := stabilize c B S
  have hu := bound n (S \ range K) (by
    intro p hp
    obtain ⟨h,hk⟩ := mem_sdiff.mp hp
    have hk' := le_of_not_gt (mt mem_range.mpr hk)
    have hp' : p.Prime := by
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact q.property
    exact ⟨hk',hp', hn p h (hbad p (by unfold K at hk';omega) hp')⟩)
  change ∑ p ∈ U, mass s p.val ≤ _
  have he : ∑ p ∈ S, mass s p = ∑ p ∈ U, mass s p.val :=
    sum_image (g := fun p : Nat.Primes => p.val) (f := mass s)
      (fun _ _ _ _ h => Subtype.ext h)
  rw [← he]
  have hlow := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S) (s₂ := range K))
    (f := mass s) (fun i _ _ => by unfold mass; positivity)
  rw [← sum_inter_add_sum_sdiff S (range K)]
  exact add_le_add hlow hu

/-- A finite weighted sum over poor prime parents suffices for pruning.
There is no restriction on how these parents cluster in short intervals. -/
theorem retained_tree (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1)
    (hpoor : Scarce c B s) :
    ∃ T : PrimeTree c, ∀ᶠ p : ℕ in atTop, p.Prime → p ∉ T.labels → ∃ n, lost c B n p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually
      (dominates (by linarith : (0:ℝ) < c-1) (show 0 < 16*B by positivity)))
  let G := {p : ℕ | N ≤ p ∧ p.Prime ∧ ∀ n, ¬lost c B n p}
  refine ⟨⟨G,roots hc hb hs ht hpoor N,fun _ h => h.2.1,16*B,by positivity,?_⟩,?_⟩
  rotate_left
  · filter_upwards [eventually_ge_atTop N] with p hp hq h
    exact not_forall_not.mp (fun hn => h ⟨hp,hq,hn⟩)
  intro p hp
  obtain ⟨hNp,hpr,hall⟩ := hp
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  have pp := zero_lt_one.trans hp1
  have lp := log_pos hp1
  have hg : Good c B p := by
    by_contra hbad
    exact hall 1 (by rw [lost]; exact .inl hbad)
  obtain ⟨n,hn⟩ := stabilize c B (pool c p)
  let S := (pool c p).filter (lost c B n)
  let U := pool c p \ S
  have hcard : (pool c p).card < 2 * U.card := by
    have hh : ¬(pool c p).card ≤ 2 * S.card :=
      fun hh => hall (n+1) (by rw [lost]; exact .inr hh)
    have he : U.card + S.card = (pool c p).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have hU : (p:ℝ)^(c-1) ≤ 16*B*log p*U.card := by
    have hl : ((pool c p).card:ℝ) ≤ 2 * U.card := by exact_mod_cast hcard.le
    linarith only [pool_bound hp1 hb hg,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ B * log p by positivity)]
  refine ⟨U,?_,?_,?_⟩
  · by_contra! ha
    have hle : (U.card:ℝ) ≤ 1 := by exact_mod_cast (show U.card ≤ 1 by omega)
    have H := hN p hNp
    rw [Real.rpow_zero,mul_one] at H
    linarith only [H,hU,mul_le_mul_of_nonneg_left hle (show 0 ≤ 16*B*log p by positivity)]
  · rw [rpow_def_of_pos pp,show log p*(c-1) = c*log p-log p by ring] at hU
    exact hU
  · intro q hq
    obtain ⟨hq',hm⟩ := mem_sdiff.mp hq
    obtain ⟨hr,hlo,_,hhi⟩ := member hq'
    have hpq := (self_le_rpow_of_one_le hp1.le hc.le).trans hlo
    refine ⟨⟨hNp.trans (by exact_mod_cast hpq),hr,fun k hk =>
      hm (mem_filter.mpr ⟨hq',hn q hq' ⟨k,hk⟩⟩)⟩,?_,?_⟩
    · simpa only [log_rpow pp] using log_le_log (rpow_pos_of_pos pp c) hlo
    · have hp' : 0 < (p+1:ℝ) := by positivity
      simpa only [log_rpow hp'] using log_lt_log (by positivity) hhi

theorem tree (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1)
    (hpoor : Scarce c B s) : Nonempty (PrimeTree c) :=
  ⟨(retained_tree hc hb hs ht hpoor).choose⟩

/-- Any fixed power saving on dyadic intervals is sufficient. -/
def FewPoor (c B : ℝ) : Prop :=
  ∃ a D : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < D ∧ ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ ¬Good c B p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
    (S.card:ℝ) ≤ D*Y^a

theorem scarce_of_dyadic {a D : ℝ} (ha : 0 ≤ a) (hs : a < s) (hD : 0 < D)
    (h : ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬Good c B p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
      (S.card:ℝ) ≤ D*Y^a) : Scarce c B s := by
  have hsp := ha.trans_lt hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually h)
  let r : ℝ := 2^(a-s)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C := ∑ p ∈ range (2^N), mass s p
  have bound (n : ℕ) (S : Finset ℕ)
      (hp : ∀ p ∈ S, p.Prime ∧ ¬Good c B p ∧ p < 2^n) :
      ∑ p ∈ S, mass s p ≤ C + D * ∑ k ∈ range n, r^k := by
    induction n generalizing S with
    | zero =>
      have h0 : 0 ≤ C := sum_nonneg fun _ _ => by unfold mass; positivity
      have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p h => by
        have hh := (hp p h).2.2
        have := (hp p h).1.one_lt
        simp only [pow_zero] at hh
        omega
      simpa [he] using h0
    | succ n ih =>
      by_cases hn : n < N
      · have hsub : S ⊆ range (2^N) := fun p h =>
          mem_range.mpr (((hp p h).2.2).trans_le (Nat.pow_le_pow_right (by decide) hn))
        exact (sum_le_sum_of_subset_of_nonneg hsub (f := mass s)
          (fun _ _ _ => by unfold mass; positivity)).trans (le_add_of_nonneg_right (by positivity))
      let T := S.filter fun p => p < 2^n
      let U := S \ T
      have hT : T ⊆ S := filter_subset _ _
      have hi := ih T fun p h =>
        ⟨(hp p (hT h)).1,(hp p (hT h)).2.1,(mem_filter.mp h).2⟩
      have hu (p) (hp' : p ∈ U) :
          p.Prime ∧ ¬Good c B p ∧ (2:ℝ)^n ≤ p ∧ (p:ℝ) < 2*2^n := by
        obtain ⟨h0,h1⟩ := mem_sdiff.mp hp'
        obtain ⟨h2,h3,h4⟩ := hp p h0
        have h5 := le_of_not_gt fun hh => h1 (mem_filter.mpr ⟨h0,hh⟩)
        rw [pow_succ'] at h4
        exact ⟨h2,h3,by exact_mod_cast h5,by exact_mod_cast h4⟩
      have hcard := hN n (by omega) U hu
      have hm : ∑ p ∈ U, mass s p ≤ D*r^n := by
        calc
          _ ≤ ∑ _p ∈ U, ((2:ℝ)^n)^(-s) := sum_le_sum fun p hp' =>
            rpow_le_rpow_of_nonpos (by positivity) (hu p hp').2.2.1 (by linarith)
          _ = U.card * ((2:ℝ)^n)^(-s) := by rw [sum_const,nsmul_eq_mul]
          _ ≤ D*((2:ℝ)^n)^a * ((2:ℝ)^n)^(-s) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by
            unfold r
            rw [mul_assoc, ← Real.rpow_add (by positivity),
              ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
              mul_comm (n:ℝ), sub_eq_add_neg]
      rw [← sum_sdiff hT, sum_range_succ, mul_add]
      unfold U at hm
      linarith
  refine ⟨C + D * ∑' k : ℕ, r^k, ?_⟩
  intro S hp
  let n := S.sup id
  have hv (p) (hh : p ∈ S) : p < 2^n :=
    lt_of_le_of_lt (le_sup (f:=id) hh) (Nat.lt_pow_self (by decide : 1 < 2))
  exact (bound n S fun p h => ⟨(hp p h).1,(hp p h).2,hv p h⟩).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hr.le h1).sum_le_tsum _ fun k _ => (pow_pos hr _).le) hD.le) _)

theorem FewPoor.scarce (h : FewPoor c B) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Scarce c B s := by
  obtain ⟨a,D,ha,ha',hD,h⟩ := h
  obtain ⟨s,hs,hs'⟩ := exists_between ha'
  exact ⟨s,ha.trans_lt hs,hs',scarce_of_dyadic ha hs hD h⟩

theorem tree_of_fewPoor (hc : 1 < c) (hb : 0 < B) (h : FewPoor c B) :
    Nonempty (PrimeTree c) := by
  obtain ⟨s,hs,ht,h'⟩ := h.scarce
  exact tree hc hb hs ht h'

theorem product_of_fewPoor {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (hc : ∀ i, 1 < c i)
    (h : ∀ i, ∃ B : ℝ, 0 < B ∧ FewPoor (c i) B)
    (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    Set.MapsTo F (Grid (fun i => MillsRigidity.W (c i))) (MillsRigidity.W d) ↔
      (∃ b ∈ MillsRigidity.W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
by
  choose B hb hh using h
  exact productClassification hc hd
    (fun i => Classical.choice (tree_of_fewPoor (hc i) (hb i) (hh i))) hF

end MillsMeasure.Prune
