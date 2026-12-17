import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataOfZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange

variable {p : ℕ} [Fact p.Prime]

def chartField {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}
    (d0 : RegularLocalChartData p w κ₀ τ) : IntermediateField d0.κ'' Ω :=
  IntermediateField.adjoin d0.κ'' (d0.R : Set Ω)

theorem chartField_subset_of_ring_subset {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {N : ℕ}
    {τ : Fin N → Ω} (d0 : RegularLocalChartData p w κ₀ τ) (T : Subfield Ω) (hF : ∀ f : d0.R, (f : Ω) ∈ T) :
    ∀ g ∈ chartField d0, g ∈ T := by
  intro g hg
  have hg' : g ∈ (chartField d0).toSubfield := hg
  rw [chartField, IntermediateField.adjoin_toSubfield] at hg'
  refine (Subfield.closure_le.2 ?_) hg'
  rintro x (⟨c, rfl⟩ | hx)
  · exact hF ⟨_, d0.R.algebraMap_mem c⟩
  · exact hF ⟨x, hx⟩

theorem rationalRank_restrict_chartField {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ₀ : Subfield Ω}
    (K : IntermediateField κ₀ Ω) {N : ℕ} {τ : Fin N → Ω} (d0 : RegularLocalChartData p w κ₀ τ) (hRk : HasRankAndResidueCoords p w K d0)
    (hF : ∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = d0.r := by
  have hcl : ThickLocalUniformization.InValuationClosure w (chartField d0 : Set Ω) (K : Set Ω) := fun g hg =>
    StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w K (chartField_subset_of_ring_subset d0 _ hF g hg)
  have hsub : {m | ∃ x : Fin m → chartField d0, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (chartField d0)) x} ⊆
      {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} := fun m ⟨x, hx⟩ =>
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hcl x hx
  have hbdd : BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} := by
    by_contra hb
    have h0 : Desingularization.rationalRank (Desingularization.restrict w K) = 0 := Nat.sSup_of_not_bddAbove hb
    have := d0.rpos
    rw [hRk.1, h0] at this
    exact lt_irrefl _ this
  have hmem : d0.r ∈ {m | ∃ x : Fin m → chartField d0, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (chartField d0)) x} := by
    refine ⟨fun i => ⟨((d0.x i : d0.R) : Ω), IntermediateField.subset_adjoin _ _ (d0.x i).2⟩, ?_⟩
    exact (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 d0.val
  apply le_antisymm
  · rw [hRk.1]
    exact csSup_le_csSup hbdd ⟨_, hmem⟩ hsub
  · exact le_csSup (hbdd.mono hsub) hmem

theorem adicCompletion_mono {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R R' : Subring Ω} (h : R ≤ R') :
    adicCompletion w R ⊆ adicCompletion w R' := by
  rintro f ⟨r, hr, hlim⟩
  let ι : R →+* R' := Subring.inclusion h
  have hI : Ideal.map ι (Ideal.span {x : R | w (x : Ω) < 1}) ≤ Ideal.span {x : R' | w (x : Ω) < 1} := by
    rw [Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  refine ⟨fun N => ι (r N), fun N => ?_, hlim⟩
  have h1 : ι (r (N + 1) - r N) ∈ Ideal.map ι ((Ideal.span {x : R | w (x : Ω) < 1}) ^ N) :=
    Ideal.mem_map_of_mem ι (hr N)
  rw [Ideal.map_pow] at h1
  rw [← map_sub]
  exact Ideal.pow_right_mono hI N h1

section
variable {Ω : Type u} [Field Ω] [CharP Ω p]

theorem pSpansWithin_of_pMonomial_change (F : Subfield Ω) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (t : ι → Ω) (t' : ι' → Ω) (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) t) (φ : (ι → Fin p) → (ι' → Fin p))
    (q : (ι → Fin p) → Ω) (hq : ∀ I, q I ∈ F) (hφ : ∀ I, PBasisAndFrobeniusFiniteness.pMonomial p t I = PBasisAndFrobeniusFiniteness.pMonomial p t' (φ I) * q I ^ p) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) t' := by
  classical
  intro f hf
  obtain ⟨a, ha, rfl⟩ := hsp f hf
  refine ⟨fun J => ∑ I ∈ Finset.univ.filter (fun I => φ I = J), q I * a I, fun J =>
    F.sum_mem fun I _ => F.mul_mem (hq I) (ha I), ?_⟩
  simp_rw [hφ]
  rw [← Finset.sum_fiberwise Finset.univ φ]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [(Finset.mem_filter.1 hI).2, mul_pow]; ring

theorem pIndependentWithin_of_injective_pMonomial_change (F : Subfield Ω) {n n' : ℕ} (t : Fin n → Ω) (t' : Fin n' → Ω)
    (hpi : PIndependentWithin p (F : Set Ω) t) (ψ : (Fin n' → Fin p) → (Fin n → Fin p)) (hψ : Function.Injective ψ)
    (q : (Fin n' → Fin p) → Ω) (hq : ∀ J, q J ∈ F) (hq0 : ∀ J, q J ≠ 0)
    (hmon : ∀ J, (∏ i, t' i ^ (J i : ℕ)) = (∏ i, t i ^ (ψ J i : ℕ)) * q J ^ p) :
    PIndependentWithin p (F : Set Ω) t' := by
  classical
  intro b hb hsum J
  let a : (Fin n → Fin p) → Ω := fun I => if h : ∃ J, ψ J = I then q h.choose * b h.choose else 0
  have haψ : ∀ J, a (ψ J) = q J * b J := by
    intro J
    have h : ∃ J', ψ J' = ψ J := ⟨J, rfl⟩
    simp only [a, dif_pos h]
    rw [hψ h.choose_spec]
  have ha : ∀ I, a I ∈ F := by
    intro I
    simp only [a]
    split
    · exact F.mul_mem (hq _) (hb _)
    · exact F.zero_mem
  have hsum' : ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 := by
    have hout : ∀ I ∉ Finset.univ.image ψ, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 := by
      intro I hI
      have : ¬ ∃ J, ψ J = I := fun ⟨J, hJ⟩ => hI (Finset.mem_image.2 ⟨J, Finset.mem_univ _, hJ⟩)
      simp only [a, dif_neg this, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => hout I hI),
      Finset.sum_image (fun J _ J' _ h => hψ h)]
    rw [← hsum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [haψ, hmon, mul_pow]; ring
  have h0 := hpi a ha hsum' (ψ J)
  rw [haψ] at h0
  exact (mul_eq_zero.1 h0).resolve_left (hq0 J)

end

theorem valuation_boundaryCoord_lt_one {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ₀ τ) (i : Fin d.r) : w ((d.x i : d.R) : Ω) < 1 := by
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  have hmem : d.x i ∈ IsLocalRing.maximalIdeal d.R := by
    rw [← d.rsp.1]
    exact Ideal.subset_span ⟨Fin.castAdd d.c i, Fin.append_left _ _ _⟩
  exact (d.dom (d.x i)).2.1 hmem

theorem laurentMonomial_single {Ω : Type u} [Field Ω] {r : ℕ} (X : Fin r → Ω) (i : Fin r) :
    Desingularization.LogResolution.LocalMonomialization.laurentMonomial X (Pi.single i 1) = X i := by
  classical
  unfold Desingularization.LogResolution.LocalMonomialization.laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem prod_pow_eq_prod_pow_sum_mul {Ω : Type u} [Field Ω] {r r' : ℕ} (X : Fin r → Ω) (x' : Fin r' → Ω) (A : Fin r → Fin r' → ℕ)
    (hA : ∀ i, X i = ∏ j, x' j ^ A i j) (M : Fin r → ℕ) :
    ∏ i, X i ^ M i = ∏ j, x' j ^ (∑ i, M i * A i j) := by
  calc ∏ i, X i ^ M i = ∏ i, ∏ j, x' j ^ (M i * A i j) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hA i, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_mul, mul_comm]
    _ = ∏ j, ∏ i, x' j ^ (M i * A i j) := Finset.prod_comm
    _ = ∏ j, x' j ^ (∑ i, M i * A i j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]

theorem exists_eq_div_prod_pow_of_mem_closure {Ω : Type u} [Field Ω] {κ : Subfield Ω} (R : Subalgebra κ Ω) {r r' : ℕ} (X : Fin r → Ω)
    (hXR : ∀ i, X i ∈ R) (hX0 : ∀ i, X i ≠ 0) (x' : Fin r' → Ω) (B : Fin r' → Fin r → ℤ)
    (hB : ∀ j, x' j = ∏ i, X i ^ B j i) {g : Ω} (hg : g ∈ Subring.closure ((R : Set Ω) ∪ Set.range x')) :
    ∃ a ∈ R, ∃ M : Fin r → ℕ, g = a / ∏ i, X i ^ M i := by
  have hP0 : ∀ M : Fin r → ℕ, ∏ i, X i ^ M i ≠ 0 := fun M =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hX0 i)
  have hPR : ∀ M : Fin r → ℕ, ∏ i, X i ^ M i ∈ R := fun M => prod_mem fun i _ => pow_mem (hXR i) _
  have hPadd : ∀ M M' : Fin r → ℕ, ∏ i, X i ^ (M + M') i = (∏ i, X i ^ M i) * ∏ i, X i ^ M' i := by
    intro M M'; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  induction hg using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨x, hx, 0, by simp⟩
    · refine ⟨∏ i, X i ^ (B j i).toNat, hPR _, fun i => (-B j i).toNat, ?_⟩
      rw [hB j, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hX0 i), Int.toNat_sub_toNat_neg]
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | one => exact ⟨1, one_mem _, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, M, rfl⟩ := hx
    obtain ⟨a', ha', M', rfl⟩ := hy
    refine ⟨a * ∏ i, X i ^ M' i + a' * ∏ i, X i ^ M i,
      add_mem (mul_mem ha (hPR _)) (mul_mem ha' (hPR _)), M + M', ?_⟩
    rw [hPadd, div_add_div _ _ (hP0 M) (hP0 M')]
    ring
  | neg x _ hx =>
    obtain ⟨a, ha, M, rfl⟩ := hx
    exact ⟨-a, neg_mem ha, M, by rw [neg_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, M, rfl⟩ := hx
    obtain ⟨a', ha', M', rfl⟩ := hy
    exact ⟨a * a', mul_mem ha ha', M + M', by rw [hPadd, div_mul_div_comm]⟩

section
variable {Ω : Type u} [Field Ω] [CharP Ω p]

def blockCoords {r c s : ℕ} (a : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) : Fin (r + c + s) → Ω :=
  Fin.append (Fin.append a y) W

theorem prod_blockCoords_pow {r c s : ℕ} (a : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) (I : Fin (r + c + s) → Fin p) :
    ∏ i, blockCoords a y W i ^ (I i : ℕ) = (∏ i, a i ^ (I (Fin.castAdd s (Fin.castAdd c i)) : ℕ)) *
      (∏ i, y i ^ (I (Fin.castAdd s (Fin.natAdd r i)) : ℕ)) * ∏ i, W i ^ (I (Fin.natAdd (r + c) i) : ℕ) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp [blockCoords, Fin.append_left, Fin.append_right]

theorem prod_zpow_eq_zpow_sum {ι : Type} (s : Finset ι) (X : Ω) (hX : X ≠ 0) (a : ι → ℤ) :
    ∏ j ∈ s, X ^ a j = X ^ (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hX]

theorem ext_threeBlocks {r c s : ℕ} {I J : Fin (r + c + s) → Fin p}
    (h1 : ∀ i, I (Fin.castAdd s (Fin.castAdd c i)) = J (Fin.castAdd s (Fin.castAdd c i)))
    (h2 : ∀ i, I (Fin.castAdd s (Fin.natAdd r i)) = J (Fin.castAdd s (Fin.natAdd r i)))
    (h3 : ∀ i, I (Fin.natAdd (r + c) i) = J (Fin.natAdd (r + c) i)) : I = J := by
  funext k
  refine Fin.addCases (fun k' => ?_) (fun k' => h3 k') k
  exact Fin.addCases (fun i => h1 i) (fun i => h2 i) k'

theorem pBasis_blockCoords_of_monomialChange (F : Subfield Ω) {r c s : ℕ} (X x' : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω)
    (A : Fin r → Fin r → ℕ) (B : Fin r → Fin r → ℤ) (hA : ∀ i, X i = ∏ j, x' j ^ A i j)
    (hB : ∀ j, x' j = ∏ i, X i ^ B j i) (hBA : ∀ j k, ∑ i, B j i * (A i k : ℤ) = if j = k then 1 else 0)
    (hX0 : ∀ i, X i ≠ 0) (hXF : ∀ i, X i ∈ F) (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) (blockCoords X y W))
    (hpi : PIndependentWithin p (F : Set Ω) (blockCoords X y W)) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) (blockCoords x' y W) ∧ PIndependentWithin p (F : Set Ω) (blockCoords x' y W) := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hx'F : ∀ j, x' j ∈ F := fun j => by
    rw [hB j]; exact prod_mem fun i _ => zpow_mem (hXF i) _
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => by
    rw [hB j]; exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hX0 i)
  refine ⟨?_, ?_⟩
  · let u : (Fin (r + c + s) → Fin p) → Fin r → ℕ := fun I k =>
      ∑ i, (I (Fin.castAdd s (Fin.castAdd c i)) : ℕ) * A i k
    let φ : (Fin (r + c + s) → Fin p) → (Fin (r + c + s) → Fin p) := fun I =>
      Fin.append (Fin.append (fun k => (⟨u I k % p, Nat.mod_lt _ hp0⟩ : Fin p))
        (fun i => I (Fin.castAdd s (Fin.natAdd r i)))) (fun i => I (Fin.natAdd (r + c) i))
    refine pSpansWithin_of_pMonomial_change F (blockCoords X y W) (blockCoords x' y W) hsp φ (fun I => ∏ k, x' k ^ (u I k / p))
      (fun I => prod_mem fun k _ => pow_mem (hx'F k) _) fun I => ?_
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    rw [prod_blockCoords_pow, prod_blockCoords_pow]
    simp only [φ, Fin.append_left, Fin.append_right]
    have hX : ∏ i, X i ^ (I (Fin.castAdd s (Fin.castAdd c i)) : ℕ) =
        (∏ k, x' k ^ (u I k % p)) * (∏ k, x' k ^ (u I k / p)) ^ p := by
      rw [prod_pow_eq_prod_pow_sum_mul X x' A hA, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (u I k / p) p, Nat.mod_add_div]
    rw [hX]; ring
  · let v : (Fin (r + c + s) → Fin p) → Fin r → ℤ := fun J i =>
      ∑ j, B j i * (J (Fin.castAdd s (Fin.castAdd c j)) : ℤ)
    have hvnn : ∀ J i, 0 ≤ v J i % (p : ℤ) := fun J i => Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
    have hvlt : ∀ J i, (v J i % (p : ℤ)).toNat < p := fun J i => by
      have := Int.emod_lt_of_pos (v J i) (by exact_mod_cast hp0 : (0 : ℤ) < p)
      omega
    let ψ : (Fin (r + c + s) → Fin p) → (Fin (r + c + s) → Fin p) := fun J =>
      Fin.append (Fin.append (fun i => (⟨(v J i % (p : ℤ)).toNat, hvlt J i⟩ : Fin p))
        (fun i => J (Fin.castAdd s (Fin.natAdd r i)))) (fun i => J (Fin.natAdd (r + c) i))
    have hrec : ∀ J k, ∑ i, v J i * (A i k : ℤ) = (J (Fin.castAdd s (Fin.castAdd c k)) : ℤ) := by
      intro J k
      simp only [v, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, B j i * (J (Fin.castAdd s (Fin.castAdd c j)) : ℤ) * (A i k : ℤ) =
          (J (Fin.castAdd s (Fin.castAdd c j)) : ℤ) * (if j = k then 1 else 0) := by
        intro j
        rw [← hBA j k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hψ : Function.Injective ψ := by
      intro J J' h
      have hl : ∀ i, v J i % (p : ℤ) = v J' i % (p : ℤ) := by
        intro i
        have := congrFun h (Fin.castAdd s (Fin.castAdd c i))
        simp only [ψ, Fin.append_left, Fin.mk.injEq] at this
        have e1 := Int.toNat_of_nonneg (hvnn J i)
        have e2 := Int.toNat_of_nonneg (hvnn J' i)
        rw [← e1, ← e2, this]
      refine ext_threeBlocks (fun k => ?_) (fun i => ?_) (fun i => ?_)
      · have hz : ∀ i, (v J i : ZMod p) = (v J' i : ZMod p) := fun i =>
          (ZMod.intCast_eq_intCast_iff' _ _ _).2 (hl i)
        have hk : (((J (Fin.castAdd s (Fin.castAdd c k)) : ℕ) : ℤ) : ZMod p) =
            (((J' (Fin.castAdd s (Fin.castAdd c k)) : ℕ) : ℤ) : ZMod p) := by
          rw [← hrec J k, ← hrec J' k]; push_cast; simp_rw [hz]
        push_cast at hk
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hk
        rw [Nat.mod_eq_of_lt (J _).2, Nat.mod_eq_of_lt (J' _).2] at this
        exact Fin.ext this
      · have := congrFun h (Fin.castAdd s (Fin.natAdd r i))
        simpa [ψ, Fin.append_left, Fin.append_right] using this
      · have := congrFun h (Fin.natAdd (r + c) i)
        simpa [ψ, Fin.append_right] using this
    refine pIndependentWithin_of_injective_pMonomial_change F (blockCoords X y W) (blockCoords x' y W) hpi ψ hψ (fun J => ∏ i, X i ^ (v J i / (p : ℤ)))
      (fun J => prod_mem fun i _ => zpow_mem (hXF i) _)
      (fun J => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hX0 i)) fun J => ?_
    rw [prod_blockCoords_pow, prod_blockCoords_pow]
    simp only [ψ, Fin.append_left, Fin.append_right]
    have hx : ∏ j, x' j ^ (J (Fin.castAdd s (Fin.castAdd c j)) : ℕ) = ∏ i, X i ^ v J i := by
      calc ∏ j, x' j ^ (J (Fin.castAdd s (Fin.castAdd c j)) : ℕ)
          = ∏ j, ∏ i, X i ^ (B j i * (J (Fin.castAdd s (Fin.castAdd c j)) : ℤ)) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [hB j, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← zpow_natCast, ← zpow_mul]
        _ = ∏ i, ∏ j, X i ^ (B j i * (J (Fin.castAdd s (Fin.castAdd c j)) : ℤ)) := Finset.prod_comm
        _ = ∏ i, X i ^ v J i := Finset.prod_congr rfl fun i _ => prod_zpow_eq_zpow_sum _ _ (hX0 i) _
    have hX : ∏ i, X i ^ v J i =
        (∏ i, X i ^ ((v J i % (p : ℤ)).toNat)) * (∏ i, X i ^ (v J i / (p : ℤ))) ^ p := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e1 : X i ^ ((v J i % (p : ℤ)).toNat) = X i ^ (v J i % (p : ℤ)) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (hvnn J i)]
      have e2 : (X i ^ (v J i / (p : ℤ))) ^ p = X i ^ ((v J i / (p : ℤ)) * p) := by
        rw [← zpow_natCast, ← zpow_mul]
      rw [e1, e2, ← zpow_add₀ (hX0 i), Int.emod_add_ediv_mul]
    rw [hx, hX]; ring

theorem pBasis_blockCoords_of_monomialChange_of_cast (F : Subfield Ω) {r c s r2 c2 s2 : ℕ} (X x' : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω)
    (x2 : Fin r2 → Ω) (y2 : Fin c2 → Ω) (W2 : Fin s2 → Ω) (hr : r2 = r) (hc : c2 = c) (hs : s2 = s)
    (hx2 : ∀ k, x2 k = x' (Fin.cast hr k)) (hy2 : ∀ k, y2 k = y (Fin.cast hc k)) (hW2 : ∀ k, W2 k = W (Fin.cast hs k))
    (A : Fin r → Fin r → ℕ) (B : Fin r → Fin r → ℤ) (hA : ∀ i, X i = ∏ j, x' j ^ A i j)
    (hB : ∀ j, x' j = ∏ i, X i ^ B j i) (hBA : ∀ j k, ∑ i, B j i * (A i k : ℤ) = if j = k then 1 else 0)
    (hX0 : ∀ i, X i ≠ 0) (hXF : ∀ i, X i ∈ F) (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) (blockCoords X y W))
    (hpi : PIndependentWithin p (F : Set Ω) (blockCoords X y W)) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) (blockCoords x2 y2 W2) ∧ PIndependentWithin p (F : Set Ω) (blockCoords x2 y2 W2) := by
  subst hr hc hs
  have e1 : x2 = x' := funext fun k => by simpa using hx2 k
  have e2 : y2 = y := funext fun k => by simpa using hy2 k
  have e3 : W2 = W := funext fun k => by simpa using hW2 k
  subst e1 e2 e3
  exact pBasis_blockCoords_of_monomialChange F X x2 y2 W2 A B hA hB hBA hX0 hXF hsp hpi

theorem exponent_inverse_of_multiplicativelyIndependentValues {r r' : ℕ} (X : Fin r → Ω) (x' : Fin r' → Ω) (A : Fin r → Fin r' → ℕ) (B : Fin r' → Fin r → ℤ)
    (w : Valuation Ω ℝ≥0) (hVI : Desingularization.MultiplicativelyIndependentValues w x') (hA : ∀ i, X i = ∏ j, x' j ^ A i j)
    (hB : ∀ j, x' j = ∏ i, X i ^ B j i) : ∀ j k, ∑ i, B j i * (A i k : ℤ) = if j = k then 1 else 0 := by
  classical
  intro j k
  have hx0 : ∀ k, x' k ≠ 0 := fun k => by simpa using hVI.1 k
  have h1 : x' j = ∏ k, x' k ^ (∑ i, B j i * (A i k : ℤ)) := by
    calc x' j = ∏ i, ∏ k, x' k ^ (B j i * (A i k : ℤ)) := by
          rw [hB j]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hA i, ← Finset.prod_zpow]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = ∏ k, ∏ i, x' k ^ (B j i * (A i k : ℤ)) := Finset.prod_comm
      _ = ∏ k, x' k ^ (∑ i, B j i * (A i k : ℤ)) := Finset.prod_congr rfl fun k _ => prod_zpow_eq_zpow_sum _ _ (hx0 k) _
  let a : Fin r' → ℤ := fun k => ∑ i, B j i * (A i k : ℤ) - if j = k then 1 else 0
  have ha : a = 0 := by
    refine hVI.2 a ?_
    have hprod : ∏ k, x' k ^ a k = 1 := by
      have : ∏ k, x' k ^ a k = (∏ k, x' k ^ (∑ i, B j i * (A i k : ℤ))) * (x' j)⁻¹ := by
        simp only [a, zpow_sub₀ (hx0 _), div_eq_mul_inv, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_inv_distrib, Finset.prod_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      rw [this, ← h1, mul_inv_cancel₀ (hx0 j)]
    have := congrArg w hprod
    rw [map_prod, map_one] at this
    simpa [map_zpow₀] using this
  have := congrFun ha k
  simp only [a, Pi.zero_apply] at this
  omega

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange
