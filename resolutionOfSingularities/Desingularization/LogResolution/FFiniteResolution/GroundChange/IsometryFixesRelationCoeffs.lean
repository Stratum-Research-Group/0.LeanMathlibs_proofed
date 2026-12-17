import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaloisIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalPBasisCoordinates
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

private lemma mvPowerSeries_map_map {σ : Type} {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S)
    (g : S →+* U) (F : MvPowerSeries σ R) : map g (map f F) = map (g.comp f) F := by
  ext I; simp [coeff_map]

private theorem apply_coeff_eq_of_isIsometryFixing_of_taylor_factor (T : UltrametricSetting p η n n' j) (hO : T.OrthonormalOverUnitBall) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ x, constantCoeff (tay' x) = x) (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
    (hfac : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
    {M : ℕ} (h : Fin M → K) (A B : Matrix (Fin M) (Fin M) P) (hW : IsOrthonormalFlagBasis T h A)
    (hB : ∀ a l, B a l ∈ T.K') (hBA : B * A = 1)
    (y : K) (a : Fin M → P) (ha : ∀ l, a l ∈ T.K') (hy : η y = ∑ l, a l * η (h l))
    (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q) (hg : IsIsometryFixing (Set.range fun h => E.i (η h)) g) (l₀ : Fin M) :
    g (E.i (a l₀)) = E.i (a l₀) := by
  classical
  obtain ⟨τ, σ, hτ, -, hσ, hσ0, hL, hst⟩ := T.act E g hg
  set iR : P →+* E.Q := (E.i : P →+* E.Q) with hiR
  set gR : E.Q →+* E.Q := (g : E.Q →+* E.Q) with hgR
  set st' : Fin j → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun i => map iR (T.st i) with hst'
  have hst0 : ∀ i, constantCoeff (st' i) = 0 := fun i => by
    simp only [hst', constantCoeff_map, Desingularization.LogResolution.DeckTransformations.InverseSeries.constantCoeff_baseSeries, map_zero]
  have hsP : HasSubst T.st := hasSubst_of_constantCoeff_zero (Desingularization.LogResolution.DeckTransformations.InverseSeries.constantCoeff_baseSeries T)
  have hsQ : HasSubst st' := hasSubst_of_constantCoeff_zero hst0
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτ m).2
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hgst : HasSubst fun i => map gR (st' i) :=
    hasSubst_of_constantCoeff_zero fun i => by simp [constantCoeff_map, hst0]
  have hxK : ∀ a, ∑ l, A a l * η (h l) ∈ T.KK := fun a =>
    T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hW.mem a l)) (T.L_le (h l))
  let x : Fin M → T.KK := fun a => ⟨∑ l, A a l * η (h l), hxK a⟩
  have hAA : ∀ a, (x a : P) ∈ T.adjoinRangeClosure := fun a => by
    unfold UltrametricSetting.adjoinRangeClosure
    apply subset_closure
    rw [SetLike.mem_coe]
    show ∑ l, A a l * η (h l) ∈ _
    refine sum_mem fun l _ => mul_mem ?_ ?_
    · exact Subring.subset_closure (Set.mem_union_left _ (hW.mem a l))
    · exact Subring.subset_closure (Set.mem_union_right _ ⟨h l, rfl⟩)
  have hO' := hO M x (fun s => ⟨hAA s, hW.le s⟩) (fun c hc' s => hW.orth c hc' s) E
  have hη_eq : ∀ l, (⟨η (h l), T.L_le (h l)⟩ : T.KK) = ∑ b, ⟨B l b, T.le₂ (hB l b)⟩ * x b := by
    intro l
    have hP : η (h l) = ∑ b, B l b * ∑ m, A b m * η (h m) := by
      calc η (h l) = ∑ m, (B * A) l m * η (h m) := by rw [hBA]; simp [Matrix.one_apply]
        _ = _ := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
    exact Subtype.ext (by simpa [x] using hP)
  let cA : Fin M → Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b m => map iR (tay' ⟨A b m, hW.mem b m⟩)
  let dB : Fin M → Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l b => map iR (tay' ⟨B l b, hB l b⟩)
  let ca : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l => map iR (tay' ⟨a l, ha l⟩)
  let Xt : Fin M → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun b => map iR (T.taylor (x b))
  let Et : Fin M → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun l => map iR (T.taylor ⟨η (h l), T.L_le (h l)⟩)
  let Ey : MvPowerSeries (Fin n ⊕ Fin n') E.Q := map iR (T.taylor ⟨η y, T.L_le y⟩)
  have hmapst : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map iR (subst T.st c) = subst st' (map iR c) := fun c => by
    rw [map_subst hsP]
  have hEy : Ey = ∑ l, subst st' (ca l) * Et l := by
    have hyK : (⟨η y, T.L_le y⟩ : T.KK) = ∑ l, (⟨a l, T.le₂ (ha l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ :=
      Subtype.ext (by simpa using hy)
    simp only [Ey, Et, ca]
    rw [hyK, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, ← hmapst, ← hfac ⟨a l, ha l⟩]
  have hEt : ∀ l, Et l = ∑ b, subst st' (dB l b) * Xt b := by
    intro l
    simp only [Xt, Et, dB]
    rw [hη_eq l, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, ← hmapst, ← hfac ⟨B l b, hB l b⟩]
  let Hh : MvPowerSeries (Fin n ⊕ Fin n') E.Q →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    (substAlgHom hτs : MvPowerSeries (Fin n ⊕ Fin n') E.Q →ₐ[E.Q] _).toRingHom.comp (map gR)
  have hHh : ∀ F, Hh F = subst τ (map gR F) := fun F => by
    simp [Hh, coe_substAlgHom]
  let Sst : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    (substAlgHom hsQ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q →ₐ[E.Q] _).toRingHom
  have hSst : ∀ c, Sst c = subst st' c := fun c => by simp [Sst]
  have hHE : ∀ l, Hh (Et l) = Et l := fun l => by
    rw [hHh]; simp only [Et]; rw [mvPowerSeries_map_map, hL (h l)]
  have hHy : Hh Ey = Ey := by
    rw [hHh]; simp only [Ey]; rw [mvPowerSeries_map_map, hL y]
  have hHS : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Hh (subst st' c) = subst st' (subst σ (map gR c)) := fun c => by
    rw [hHh, map_subst hsQ, subst_comp_subst_apply hgst hτs]
    have : (fun i => subst τ (map gR (st' i))) = fun i => subst st' (σ i) := by
      funext i; rw [← hst i]; simp only [hst']; rw [mvPowerSeries_map_map]
    rw [this, ← subst_comp_subst_apply hσs hsQ]
  let d : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l => subst σ (map gR (ca l)) - ca l
  have hsum : ∑ l, subst st' (d l) * Et l = 0 := by
    have h1 := hHy
    rw [hEy, map_sum] at h1
    simp_rw [map_mul, hHS, hHE] at h1
    have hd : ∀ l, subst st' (d l) = subst st' (subst σ (map gR (ca l))) - subst st' (ca l) := fun l => by
      rw [← hSst, ← hSst, ← hSst, map_sub]
    simp_rw [hd, sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  let N : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b => ∑ l, d l * dB l b
  have hNX : ∑ b, subst st' (N b) * Xt b = 0 := by
    rw [← hsum]
    simp_rw [hEt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [N, ← hSst, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have hgi' : ∀ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) I, ‖coeff I (map gR (map iR F))‖ = ‖coeff I F‖ :=
    fun F I => by
      rw [coeff_map, coeff_map, hgR, hiR]
      exact (hg.1 (E.i (coeff I F))).trans (E.iso _)
  have hi' : ∀ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) I, ‖coeff I (map iR F)‖ = ‖coeff I F‖ :=
    fun F I => by rw [coeff_map, hiR]; exact E.iso _
  have hNb : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (N b) := fun b => by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ?_ ?_) ?_
    · refine ⟨‖a l‖, fun I => Desingularization.LogResolution.DeckTransformations.InverseSeries.norm_coeff_subst_le hσ0 (fun m => (hσ.1 m).1) (norm_nonneg _) (fun I => ?_) I⟩
      simp only [ca]; rw [hgi']; exact hle _ I
    · exact ⟨‖a l‖, fun I => by simp only [ca]; rw [hi']; exact hle _ I⟩
    · exact ⟨‖B l b‖, fun I => by simp only [dB]; rw [hi']; exact hle _ I⟩
  have hN0 : ∀ b, N b = 0 := fun b => by
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (N b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b', subst st' (N b') * Xt b') := hO' N hNb b
    rw [hNX] at h1
    have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (0 : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = 0 := by simp [Desingularization.NonarchimedeanAnalysis.supNorm]
    rw [h0] at h1
    ext I
    rw [map_zero, ← norm_le_zero_iff]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hNb b) I).trans h1
  have hBAs : ∀ l m, ∑ b, dB l b * cA b m = if l = m then 1 else 0 := by
    intro l m
    have hK : (∑ b, (⟨B l b, hB l b⟩ : T.K') * ⟨A b m, hW.mem b m⟩) = if l = m then 1 else 0 := by
      apply Subtype.ext
      have : (B * A) l m = if l = m then 1 else 0 := by rw [hBA, Matrix.one_apply]
      rw [Matrix.mul_apply] at this
      push_cast
      rw [this]; split_ifs <;> simp
    simp only [dB, cA, ← map_mul, ← map_sum, hK]
    split_ifs <;> simp
  have hd0 : d l₀ = 0 := by
    have : d l₀ = ∑ b, N b * cA b l₀ := by
      simp only [N, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hBAs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [this]; simp [hN0]
  have hcc := congrArg constantCoeff hd0
  simp only [d, ca, map_sub, Desingularization.LogResolution.DeckTransformations.InverseSeries.constantCoeff_subst_of_constantCoeff_eq_zero hσ0, constantCoeff_map, hc, map_zero] at hcc
  exact sub_eq_zero.1 hcc

theorem apply_coeff_eq_of_isIsometryFixing [Fact p.Prime] [CharP P p] (T : UltrametricSetting p η n n' j) (hO : T.OrthonormalOverUnitBall) {M M1 : ℕ} (h : Fin M → K)
    (A : Matrix (Fin M) (Fin M) P) (hW : IsOrthonormalFlagBasis T h A) (h1 : Fin M1 → K) (a : Matrix (Fin M1) (Fin M) P)
    (ha : ∀ r l, a r l ∈ T.K') (hae : ∀ r, η (h1 r) = ∑ l, a r l * η (h l)) (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q)
    (hg : IsIsometryFixing (Set.range fun h => E.i (η h)) g) (r : Fin M1) (l : Fin M) :
    g (E.i (a r l)) = E.i (a r l) := by
  obtain ⟨tay', hc, -, hle, hfac⟩ := Desingularization.LogResolution.DeckTransformations.RestrictTaylor.exists_ringHom_taylor_eq_subst_baseSeries Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T
  obtain ⟨B, hB, hBA⟩ := Desingularization.LogResolution.DeckTransformations.InverseSeries.exists_mul_eq_one_of_isOrthonormalFlagBasis T h A hW
  exact apply_coeff_eq_of_isIsometryFixing_of_taylor_factor T hO tay' hc hle hfac h A B hW hB hBA (h1 r) (a r) (ha r) (hae r) E g hg l

end

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem isometryFixingFixesRelationCoeff [CharP k p] : IsometryFixingFixesRelationCoeff k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hjs F hO E g hg r l
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact apply_coeff_eq_of_isIsometryFixing Y.T.toUltrametricSetting hO F.h F.A (isOrthonormalFlagBasis_coeffFrame k p F) F.h1 F.a F.a_mem F.a_eq E g hg r l

end

section

private lemma matrix_inv_map {R S : Type u} [Field R] [Field S] {m : ℕ} (f : R →+* S)
    (M : Matrix (Fin m) (Fin m) R) : (M.map f)⁻¹ = M⁻¹.map f := by
  by_cases h : IsUnit M.det
  · apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ h, Matrix.map_one _ (map_zero f) (map_one f)]
  · have h2 : ¬ IsUnit (M.map f).det := by
      have : (M.map f).det = f M.det := (RingHom.map_det f M).symm
      rw [this, isUnit_iff_ne_zero, map_ne_zero]
      rw [isUnit_iff_ne_zero] at h; exact h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h2]
    ext a b; simp

variable {N : Type u} [NormedField N] {j m M1 : ℕ}

private lemma pairAgreesWithRelationCoeffs_comp_iff {Ω Ω' : Type u} [NormedField Ω] [NormedField Ω'] (t : Fin j → N)
    (a : Matrix (Fin M1) (Fin m) N) (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N) (i₁ i₂ : N →+* Ω)
    (g : Ω →+* Ω') (hg : ∀ x, ‖g x‖ = ‖x‖) :
    PairAgreesWithRelationCoeffs t a c mm (g.comp i₁) (g.comp i₂) ↔ PairAgreesWithRelationCoeffs t a c mm i₁ i₂ := by
  have key : ∀ (k₁ k₂ : N →+* Ω) (x y : Fin m),
      ‖(mm.map (g.comp k₁) * (mm.map (g.comp k₂))⁻¹) x y‖ = ‖(mm.map k₁ * (mm.map k₂)⁻¹) x y‖ := by
    intro k₁ k₂ x y
    have e : mm.map (g.comp k₁) * (mm.map (g.comp k₂))⁻¹ = (mm.map k₁ * (mm.map k₂)⁻¹).map g := by
      have e1 : ∀ k : N →+* Ω, mm.map (g.comp k) = (mm.map k).map g := fun k => by ext; rfl
      rw [e1, e1, matrix_inv_map, ← Matrix.map_mul]
    rw [e, Matrix.map_apply, hg]
  simp only [PairAgreesWithRelationCoeffs, PairAgreesWithWeightedTransition, RingHom.comp_apply, key, g.injective.eq_iff]

private lemma norm_diagonalInvMul_map_mul_inv_le {Ω : Type u} [NormedField Ω] {m : ℕ} (AK : Matrix (Fin m) (Fin m) N)
    (hd : ∀ a, AK a a ≠ 0) (i₁ i₂ : N →+* Ω) (h₁ : ∀ x, ‖i₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖i₂ x‖ = ‖x‖)
    (hW : ∀ a l, ‖(AK.map i₁ * (AK.map i₂)⁻¹) a l‖ ≤ 1) (a l : Fin m) :
    ‖((Matrix.diagonal (fun a => (AK a a)⁻¹) * AK).map i₁ *
      ((Matrix.diagonal (fun a => (AK a a)⁻¹) * AK).map i₂)⁻¹) a l‖ ≤ ‖AK a a‖⁻¹ / ‖AK l l‖⁻¹ := by
  classical
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
    Matrix.mul_inv_rev]
  have hinv : (Matrix.diagonal fun a => i₂ (AK a a)⁻¹)⁻¹ = Matrix.diagonal fun a => i₂ (AK a a) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with b
    rw [← map_mul, mul_inv_cancel₀ (hd b), map_one]
  rw [hinv, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul, norm_mul, norm_mul,
    h₁, h₂, norm_inv, div_inv_eq_mul]
  calc ‖AK a a‖⁻¹ * ‖(AK.map i₁ * (AK.map i₂)⁻¹) a l‖ * ‖AK l l‖ ≤ ‖AK a a‖⁻¹ * 1 * ‖AK l l‖ := by
        gcongr; exact hW a l
    _ = ‖AK a a‖⁻¹ * ‖AK l l‖ := by rw [mul_one]

end

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem restrictedPairsOfAmbientFieldSatisfyCondition [CharP k p] : RestrictedPairsOfAmbientFieldSatisfyCondition k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hWd tK aK mmK htK haK hmmK Ω _ _ φ₁ φ₂
    hiso hag
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  let kK : k →+* Y.T.KK := (algebraMap k P).codRestrict Y.T.KK fun c => Y.T.le₂ (Y.T.le₁ (Y.T.P₀_k c))
  have hkη : ∀ c : k, kK c = ⟨η (algebraMap k K c), Y.T.L_le _⟩ := fun c => Subtype.ext (by simp [kK])
  have hφk : ∀ c : k, φ₁ (kK c) = φ₂ (kK c) := fun c => by rw [hkη]; exact hag _
  let _ : Algebra k Ω := (φ₁.comp kK).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
    rw [show algebraMap k Ω c = φ₁ (kK c) from rfl, (hiso _).1]
    exact Y.T.big.triv c hc
  obtain ⟨Q, _, _, _, jj, hBig, hjiso, hcard⟩ :=
    Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.smallExtensionEmbeds Ω htriv (max Cardinal.aleph0 (#P))
  have hQ : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q := ⟨hBig.ac, hBig.sph, hBig.onto⟩
  have hc0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_left _ _) hcard
  have hcP : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_right _ _) hcard
  let jr : Ω →+* Q := jj.toRingHom
  have hjr : ∀ x, ‖jr x‖ = ‖x‖ := hjiso
  let ψ₁ : Y.T.KK →+* Q := jr.comp φ₁
  let ψ₂ : Y.T.KK →+* Q := jr.comp φ₂
  have hψ₁ : ∀ x, ‖ψ₁ x‖ = ‖x‖ := fun x => (hjr _).trans (hiso x).1
  have hψ₂ : ∀ x, ‖ψ₂ x‖ = ‖x‖ := fun x => (hjr _).trans (hiso x).2
  have hψk : ∀ c : k, ψ₁ (kK c) = algebraMap k Q c := fun c => jj.commutes c
  obtain ⟨ι, hιiso, hι⟩ := Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.smallExtensionEmbeds Q hQ Y.T.KK P ψ₁ Y.T.KK.subtype hψ₁ (fun x => rfl) hc0 hcP
  have hιk : ∀ c : k, ι (algebraMap k P c) = algebraMap k Q c := fun c => by
    rw [← hψk, ← hι]; rfl
  let ιA : P →ₐ[k] Q := { ι with commutes' := hιk }
  let E : BigIsometricExtension k P := { Q := Q, big := hBig, i := ιA, iso := hιiso }
  let Mf : Subfield Q := ψ₁.fieldRange
  let e : Y.T.KK ≃+* Mf := RingEquiv.ofBijective (ψ₁.rangeRestrictField)
    ⟨fun x y hxy => ψ₁.injective (congrArg Subtype.val hxy), by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩⟩
  have he : ∀ x, e.symm ⟨ψ₁ x, RingHom.mem_fieldRange.2 ⟨x, rfl⟩⟩ = x := fun x =>
    e.symm_apply_eq.2 (Subtype.ext rfl)
  let σ : Mf →+* Q := ψ₂.comp e.symm.toRingHom
  have hσiso : ∀ y : Mf, ‖σ y‖ = ‖(y : Q)‖ := by
    rintro ⟨_, x, rfl⟩
    show ‖ψ₂ (e.symm ⟨ψ₁ x, _⟩)‖ = ‖ψ₁ x‖
    rw [he, hψ₁, hψ₂]
  have hMc : #Mf < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
    refine lt_of_le_of_lt ?_ hcP
    exact (Cardinal.mk_le_of_injective e.symm.injective).trans
      (Cardinal.mk_le_of_injective Subtype.val_injective)
  obtain ⟨g0, hg0iso, hg0⟩ := Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.isometryExtends Q hQ Mf σ hσiso (Or.inl ⟨hc0, hMc⟩)
  have hgψ : ∀ x, g0 (ψ₁ x) = ψ₂ x := fun x => by
    have := hg0 ⟨ψ₁ x, RingHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
    rw [this]
    show ψ₂ (e.symm _) = _
    rw [he]
  have hgk : ∀ c : k, g0 (algebraMap k Q c) = algebraMap k Q c := fun c => by
    rw [← hψk, hgψ]
    show jr (φ₂ (kK c)) = jr (φ₁ (kK c))
    rw [hφk]
  let g : Q ≃ₐ[k] Q := AlgEquiv.ofRingEquiv (f := g0) hgk
  have hιψ : ∀ x : Y.T.KK, ι x = ψ₁ x := fun x => hι x
  have hg : IsIsometryFixing (Set.range fun h => E.i (η h)) g := by
    refine ⟨fun x => hg0iso x, ?_⟩
    rintro _ ⟨h, rfl⟩
    show g0 (ι (η h)) = ι (η h)
    have h1 : ι (η h) = ψ₁ ⟨η h, Y.T.L_le h⟩ := hιψ ⟨η h, Y.T.L_le h⟩
    rw [h1, hgψ]
    show jr (φ₂ _) = jr (φ₁ _)
    rw [hag]
  have hWi := isFrameDistLE_one_of_coeffFrame k p .top K P v G η n t s e' j hj hη hF hsj Y hO F E g hg
  have hRel := isometryFixingFixesRelationCoeff k p K P v G η n t s e' j hj hη hF hsj Y hjs F hO E g hg
  let i₁ : Y.T.K' →+* Q := jr.comp (φ₁.comp (Subfield.inclusion Y.T.le₂))
  let i₂ : Y.T.K' →+* Q := jr.comp (φ₂.comp (Subfield.inclusion Y.T.le₂))
  have hi₁ : ∀ y : Y.T.K', i₁ y = ι (y : P) := fun y => (hιψ (Subfield.inclusion Y.T.le₂ y)).symm
  have hi₂ : ∀ y : Y.T.K', i₂ y = g (E.i (y : P)) := fun y => by
    show ψ₂ (Subfield.inclusion Y.T.le₂ y) = g0 (ι (y : P))
    rw [← hgψ]; exact congrArg g0 (hi₁ y)
  have h₁ : ∀ y, ‖i₁ y‖ = ‖y‖ := fun y => (hjr _).trans (hiso _).1
  have h₂ : ∀ y, ‖i₂ y‖ = ‖y‖ := fun y => (hjr _).trans (hiso _).2
  let AK : Matrix (Fin F.M) (Fin F.M) Y.T.K' := Matrix.of fun a l => ⟨F.A a l, F.A_mem a l⟩
  have hd : ∀ a, AK a a ≠ 0 := fun a h0 => (F.diag a).2 (congrArg Subtype.val h0)
  have hmm : mmK = Matrix.diagonal (fun a => (AK a a)⁻¹) * AK := by
    ext a l
    rw [Matrix.diagonal_mul, Subfield.coe_mul, Subfield.coe_inv, hmmK]
    rfl
  have hA1 : AK.map i₁ = F.A.map E.i := by ext a l; exact hi₁ _
  have hA2 : AK.map i₂ = F.A.map fun x => g (E.i x) := by ext a l; exact hi₂ _
  have hZ : PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂ := by
    refine ⟨⟨fun a => ?_, fun a l => ?_, fun a l => ?_⟩, fun r l => ?_⟩
    · have ht : Subfield.inclusion Y.T.le₂ (tK a) = ⟨η (t (Fin.castLE hj a)), Y.T.L_le _⟩ :=
        Subtype.ext (htK a)
      show jr (φ₁ _) = jr (φ₂ _)
      rw [ht, hag]
    · rw [hmm]
      exact norm_diagonalInvMul_map_mul_inv_le AK hd i₁ i₂ h₁ h₂ (fun a l => by rw [hA1, hA2]; exact (hWi a l).1) a l
    · rw [hmm]
      exact norm_diagonalInvMul_map_mul_inv_le AK hd i₂ i₁ h₂ h₁ (fun a l => by rw [hA1, hA2]; exact (hWi a l).2) a l
    · rw [hi₁, hi₂, haK]
      exact (hRel r l).symm
  exact (pairAgreesWithRelationCoeffs_comp_iff tK aK _ mmK _ _ jr hjr).1 hZ

theorem existsSeparableSubfieldPairCondition_of_closedSimpleExt [CharP k p] (hK1 : ExistsClosedSeparableSimpleExtensionPairs k p) : ExistsSeparableSubfieldPairCondition k p :=
  existsSeparableSubfieldPairCondition_of_restrictedPairs k p hK1 (restrictedPairsOfAmbientFieldSatisfyCondition k p) (kappaImage_subset_coeffField k p) galoisAutomorphismExtendsIsometrically

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
