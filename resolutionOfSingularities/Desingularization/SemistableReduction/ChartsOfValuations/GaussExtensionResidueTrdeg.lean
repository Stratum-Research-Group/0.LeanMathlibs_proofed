import Desingularization.SemistableReduction.ChartsOfValuations.GaussExtensionResidue

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem trdeg_le_mk_of_adjoin_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K] (s : Set K)
    (h : IntermediateField.adjoin F s = ⊤) : Algebra.trdeg F K ≤ Cardinal.mk s := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F s) K := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin F s := by rw [h]; trivial
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin F s) (A := K) ⟨x, hx⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin F s) K :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (F := F) (E := K) (S := K)).1 this
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk F s

theorem trdeg_le_card_of_isIntegral_adjoin {E : Type u} [Field E] [Algebra k E] {l' : IntermediateField k E} {ι : Type} [Fintype ι] (z : ι → E)
    (hz : ∀ i, z i ∈ l') (hint : ∀ a ∈ l', IsIntegral (adjoin k (Set.range z)) a) :
    Algebra.trdeg k l' ≤ Fintype.card ι := by
  classical
  set F : IntermediateField k E := adjoin k (Set.range z) with hF
  have hFl : F ≤ l' := adjoin_le_iff.2 (Set.range_subset_iff.2 hz)
  rw [← trdeg_eq_of_isIntegral hFl hint]
  set s : Set F := Subtype.val ⁻¹' Set.range z with hs
  have htop : IntermediateField.adjoin k s = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hmap := IntermediateField.adjoin_map k s F.val
    have himg : (F.val : F → E) '' s = Set.range z := by
      apply Set.image_preimage_eq_of_subset
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩
    have hy : (y : E) ∈ IntermediateField.map F.val (IntermediateField.adjoin k s) := by
      rw [hmap]
      have : (⇑F.val '' s) = Set.range z := himg
      rw [this]; exact y.2
    obtain ⟨y', hy', he⟩ := (IntermediateField.mem_map _).1 hy
    have : y' = y := Subtype.ext he
    rwa [← this]
  refine (trdeg_le_mk_of_adjoin_eq_top s htop).trans ?_
  refine (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans ?_
  have : Set.range z = ((Finset.univ.image z : Finset E) : Set E) := by simp
  rw [this, Cardinal.mk_fintype]
  norm_cast
  simp only [Fintype.card_coe]
  exact Finset.card_image_le.trans (by simp)

theorem card_le_of_algebraicIndependent_of_isAlgebraic_adjoin {E : Type u} [Field E] [Algebra k E] {m t : ℕ} (y : Fin m → E)
    (hy : AlgebraicIndependent k y) (z : Fin t → E)
    (hyz : ∀ j, IsAlgebraic (Algebra.adjoin k (Set.range z)) (y j)) : m ≤ t := by
  set E0 := IntermediateField.adjoin k (Set.range z)
  set l' : IntermediateField k E := (algebraicClosure E0 E).restrictScalars k
  have hmem : ∀ x, x ∈ l' ↔ IsIntegral E0 x := fun x => Iff.rfl
  have hz : ∀ i, z i ∈ l' := fun i =>
    (hmem _).2 (isIntegral_algebraMap (R := E0) (x := ⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩))
  have hy' : ∀ j, y j ∈ l' := fun j =>
    (hmem _).2 ((IntermediateField.isAlgebraic_adjoin_iff.2 (hyz j)).isIntegral)
  have h1 := trdeg_le_card_of_isIntegral_adjoin z hz (fun x hx => (hmem x).1 hx)
  let y' : Fin m → l' := fun j => ⟨y j, hy' j⟩
  have hind : AlgebraicIndependent k y' := AlgebraicIndependent.of_comp l'.val hy
  have h2 := hind.lift_cardinalMk_le_trdeg
  have h3 := h2.trans (Cardinal.lift_le.2 h1)
  simpa using h3

section
variable {hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1} {κ : Type u} [Field κ] [Algebra k κ]
  {ρ : valuationSubalgebra hw →ₐ[k] κ} {K : IntermediateField k Ω}

theorem exists_lift_of_mem_adjoin_residue {s : ℕ} (W0v : Fin s → valuationSubalgebra hw) (hW0K : ∀ i, (W0v i : Ω) ∈ K) {c : κ}
    (hc : c ∈ Algebra.adjoin k (Set.range fun i => ρ (W0v i))) :
    ∃ x : valuationSubalgebra hw, (x : Ω) ∈ K ∧ ρ x = c := by
  have hm : Algebra.adjoin k (Set.range fun i => ρ (W0v i)) = (Algebra.adjoin k (Set.range W0v)).map ρ := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  rw [hm] at hc
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hc
  refine ⟨x, ?_, rfl⟩
  have hle : Algebra.adjoin k (Set.range W0v) ≤ Subalgebra.comap (valuationSubalgebra hw).val K.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hW0K i)
  exact hle hx

end

section
variable {hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1} {κ : Type u} [Field κ] [Algebra k κ]
  {ρ : valuationSubalgebra hw →ₐ[k] κ} {K : IntermediateField k Ω}

theorem isAlgebraic_residue_of_abhyankarInequality (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1) (hA : AbhyankarInequality k Ω w)
    (hK : Algebra.EssFiniteType k K) (W0v : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K)) → valuationSubalgebra hw)
    (hW0K : ∀ i, (W0v i : Ω) ∈ K) (hW0 : AlgebraicIndependent k (fun i => ρ (W0v i)))
    {u : Ω} (hu : u ∈ K) (h1 : w u ≤ 1) :
    IsAlgebraic (Algebra.adjoin k (Set.range fun i => ρ (W0v i))) (ρ ⟨u, h1⟩) := by
  by_contra hn
  have hind := AlgebraicIndependent.option_iff.2 ⟨hW0, hn⟩
  set V : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K) + 1) → valuationSubalgebra hw := Fin.cons ⟨u, h1⟩ W0v
  have hV : AlgebraicIndependent k (fun l => ρ (V l)) := by
    have := hind.comp (finSuccEquiv _) (finSuccEquiv _).injective
    convert this using 1
    funext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [V]
  have hr := (resIndep_iff_algebraicIndependent_residue hw ρ hρ V).2 hV
  have := le_resTrdeg_of_resIndep hw hA hK (W := fun l => (V l : Ω))
    (fun l => by refine Fin.cases ?_ (fun i => ?_) l <;> simp [V, hu, hW0K]) hr
  omega

theorem transcendental_residue_pow_div (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1) {a : Ω} (hG : IsGaussVariable w K a) {e : ℕ}
    (he : 0 < e) {h0 : Ω} (h0K : h0 ∈ K) (hwe : w a ^ e = w h0) (S : Subalgebra k κ)
    (hS : ∀ c ∈ S, ∃ x : valuationSubalgebra hw, (x : Ω) ∈ K ∧ ρ x = c) (hz : w (a ^ e / h0) ≤ 1) :
    Transcendental S (ρ ⟨a ^ e / h0, hz⟩) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hh0 : h0 ≠ 0 := by
    intro h; rw [h, map_zero] at hwe; exact pow_ne_zero e hwa hwe
  set ζv : valuationSubalgebra hw := ⟨a ^ e / h0, hz⟩
  rintro ⟨p, hp, hroot⟩
  choose x hxK hx using fun i => hS _ (p.coeff i).2
  set N := p.natDegree
  set qv : valuationSubalgebra hw := ∑ i ∈ Finset.range (N + 1), x i * ζv ^ i
  have hq0 : ρ qv = 0 := by
    rw [← hroot, Polynomial.aeval_eq_sum_range]
    simp only [qv, map_sum, map_mul, map_pow, hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hq : w (qv : Ω) < 1 := (hρ qv).1 hq0
  have hi0 : p.coeff N ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hx1 : w (x N : Ω) = 1 := by
    have h' : ρ (x N) ≠ 0 := by
      rw [hx]; exact fun h => hi0 (Subtype.ext h)
    by_contra h; exact h' ((hρ _).2 (lt_of_le_of_ne (x N).2 h))
  let h0K' : K := ⟨h0, h0K⟩
  let P : K[X] := ∑ i ∈ Finset.range (N + 1), C (⟨x i, hxK i⟩ * h0K'⁻¹ ^ i : K) * X ^ (e * i)
  have hPa : aeval a P = (qv : Ω) := by
    simp only [P, qv, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ζv, h0K', IntermediateField.algebraMap_apply]
    rw [div_pow, pow_mul, inv_pow]
    ring
  have hcoeff : P.coeff (e * N) = ⟨x N, hxK N⟩ * h0K'⁻¹ ^ N := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single N]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (Nat.eq_of_mul_eq_mul_left he h).symm
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self N)) h
  have hgauss := hG.2 (P.map (algebraMap K Ω)) (fun i => by rw [coeff_map]; exact (P.coeff i).2) (e * N)
  rw [coeff_map, eval_map_algebraMap, hPa, hcoeff] at hgauss
  have hv : w ((algebraMap K Ω) (⟨x N, hxK N⟩ * h0K'⁻¹ ^ N)) * w a ^ (e * N) = 1 := by
    simp only [h0K', IntermediateField.algebraMap_apply]
    push_cast
    rw [map_mul, map_pow, map_inv₀, hx1, pow_mul, hwe, one_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hh0))]
  rw [hv] at hgauss
  exact absurd hq (not_lt.2 hgauss)

end

end Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
