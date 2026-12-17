import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentOfInvariants
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteStability
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

namespace HahnSeriesPoints

variable {κ : Type u} [Field κ]

def residueRingHom : HahnRing κ →+* κ where
  toFun := residue
  map_one' := HahnNorm.residue_one
  map_mul' := HahnNorm.residue_mul
  map_zero' := by simp [residue]
  map_add' := HahnNorm.residue_add

theorem residueRingHom_C (c : κ) : residueRingHom (HahnSeries.C c : HahnRing κ) = c := by
  show residue (HahnSeries.C c : HahnRing κ) = c
  simp [residue, HahnSeries.C_apply]

theorem exists_fibre_point (hκ : IsAlgClosed κ) {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : φ.Flat)
    (hft : φ.FiniteType) (hs : Function.Surjective (PrimeSpectrum.comap φ)) (y : A →+* κ) :
    ∃ σ : B →+* κ, σ.comp φ = y := by
  classical
  have := hκ
  let : Algebra A B := φ.toAlgebra
  have : Algebra.FiniteType A B := hft
  have hp : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨q, hq⟩ := hs ⟨RingHom.ker y, hp⟩
  have : Nontrivial ((RingHom.ker y).Fiber B) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp
      ⟨PrimeSpectrum.preimageEquivFiber A B ⟨RingHom.ker y, hp⟩ ⟨q, hq⟩⟩
  let ψ : (RingHom.ker y).ResidueField →+* κ :=
    Ideal.ResidueField.lift (RingHom.ker y) y le_rfl (fun a ha =>
      (IsUnit.mem_submonoid_iff _).mpr (isUnit_iff_ne_zero.mpr (fun h => ha ((RingHom.mem_ker).mpr h))))
  let : Algebra (RingHom.ker y).ResidueField κ := ψ.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal ((RingHom.ker y).Fiber B)
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType (RingHom.ker y).ResidueField ((RingHom.ker y).Fiber B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ M) Ideal.Quotient.mk_surjective
  have : Module.Finite (RingHom.ker y).ResidueField ((RingHom.ker y).Fiber B ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsAlgebraic (RingHom.ker y).ResidueField ((RingHom.ker y).Fiber B ⧸ M) :=
    Algebra.IsAlgebraic.of_finite _ _
  let L : ((RingHom.ker y).Fiber B ⧸ M) →ₐ[(RingHom.ker y).ResidueField] κ := IsAlgClosed.lift
  let ι : B →ₐ[A] (RingHom.ker y).Fiber B := Algebra.TensorProduct.includeRight
  refine ⟨(L.toRingHom.comp (Ideal.Quotient.mk M)).comp ι.toRingHom, ?_⟩
  ext a
  have h1 : ι (φ a) = algebraMap (RingHom.ker y).ResidueField ((RingHom.ker y).Fiber B)
      (algebraMap A (RingHom.ker y).ResidueField a) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact ι.commutes a
  have h2 := (L.comp (Ideal.Quotient.mkₐ (RingHom.ker y).ResidueField M)).commutes
    (algebraMap A (RingHom.ker y).ResidueField a)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h1]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  rw [h2]
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ a

theorem norm_single_one_lt_one : hahnNorm (HahnSeries.single (1 : NNReal) (1 : κ) : HahnRing κ) < 1 := by
  rw [HahnNorm.hahnNorm_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero]
  simp

theorem exists_common_divisor (V : Finset (HahnRing κ)) (hV : ∀ x ∈ V, hahnNorm x < 1) :
    ∃ t : HahnRing κ, t ≠ 0 ∧ hahnNorm t < 1 ∧ ∀ x ∈ V, t ∣ x := by
  classical
  obtain ⟨t, ht, hmax⟩ := (insert (HahnSeries.single (1 : NNReal) (1 : κ) : HahnRing κ) V).exists_max_image
    hahnNorm (Finset.insert_nonempty _ _)
  have h1 : hahnNorm (HahnSeries.single (1 : NNReal) (1 : κ) : HahnRing κ) ≤ hahnNorm t :=
    hmax _ (Finset.mem_insert_self _ _)
  have hpos : 0 < hahnNorm (HahnSeries.single (1 : NNReal) (1 : κ) : HahnRing κ) := by
    rw [HahnNorm.hahnNorm_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero)]
    exact Real.exp_pos _
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [HahnNorm.hahnNorm_zero] at h1
    linarith
  refine ⟨t, ht0, ?_, fun x hx => (HahnNorm.dvd_iff_hahnNorm_le ht0).mpr (hmax x (Finset.mem_insert_of_mem hx))⟩
  rcases Finset.mem_insert.mp ht with h | h
  · rw [h]
    exact norm_single_one_lt_one
  · exact hV t h

theorem exists_lift_of_smooth (hSL : SmoothLiftingModPow.{u}) (hκ : IsAlgClosed κ) {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.Smooth) (hs : Function.Surjective (PrimeSpectrum.comap φ)) (y : A →+* HahnRing κ) :
    ∃ ξ : B →+* HahnRing κ, ξ.comp φ = y := by
  classical
  let : Algebra A B := φ.toAlgebra
  let : Algebra A (HahnRing κ) := y.toAlgebra
  have : Algebra.Smooth A B := hφ
  have hft : φ.FiniteType := (inferInstance : Algebra.FiniteType A B)
  obtain ⟨σ, hσ⟩ := exists_fibre_point hκ φ hφ.flat hft hs (residueRingHom.comp y)
  obtain ⟨n, f, hf, G, hG⟩ := (Algebra.Smooth.finitePresentation (R := A) (A := B)).out
  let P : MvPolynomial (Fin n) A →ₐ[A] HahnRing κ :=
    MvPolynomial.aeval (fun i => HahnSeries.C (σ (f (MvPolynomial.X i))))
  have hres : ∀ g, residueRingHom (P g) = σ (f g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      have e1 : P (MvPolynomial.C a) = y a := P.commutes a
      have e2 : f (MvPolynomial.C a) = φ a := f.commutes a
      rw [e1, e2, ← RingHom.comp_apply, ← RingHom.comp_apply, hσ]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.aeval_X, residueRingHom_C]
  have hnorm : ∀ g ∈ G, hahnNorm (P g) < 1 := by
    intro g hg
    have hg' : g ∈ RingHom.ker f.toRingHom := hG ▸ Ideal.subset_span hg
    have h0 : f g = 0 := hg'
    have : residue (P g) = 0 := by
      have := hres g
      rw [h0, map_zero] at this
      exact this
    exact HahnNorm.residue_eq_zero_iff.mp this
  obtain ⟨t, ht0, ht1, hdvd⟩ := exists_common_divisor (G.image P) (by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    exact hnorm g hg)
  let F : MvPolynomial (Fin n) A →ₐ[A] HahnRing κ ⧸ Ideal.span {t ^ 1} :=
    (Ideal.Quotient.mkₐ A (Ideal.span {t ^ 1})).comp P
  have hker : ∀ g ∈ RingHom.ker f, F g = 0 := by
    have hle : Ideal.span (G : Set (MvPolynomial (Fin n) A)) ≤ RingHom.ker F := by
      rw [Ideal.span_le]
      intro g hg
      show F g = 0
      simp only [F, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
      exact hdvd _ (Finset.mem_image_of_mem P hg)
    intro g hg
    exact hle (hG ▸ hg)
  let F' : B →ₐ[A] HahnRing κ ⧸ Ideal.span {t ^ 1} :=
    (Ideal.Quotient.liftₐ (RingHom.ker f) F hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom
  obtain ⟨g, -⟩ := hSL A B (HahnRing κ) t hφ
    (HahnNorm.isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one ht0 ht1) 1 one_pos F'
  exact ⟨g.toRingHom, RingHom.ext fun a => g.commutes a⟩

end HahnSeriesPoints

namespace JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem map_algebraMap_of_chart {h : MvPolynomial (Fin S.L) k}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ) (c : k) :
    φ (algebraMap k (S.DilatationPolynomialRing h) c) = algebraMap k _ c := by
  have e := hL.1 (algebraMap k S.ParameterPolynomialRing c)
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply k S.ParameterRing] at e
  rw [← e]
  rfl

private theorem dilatation_ringHom_ext {R Q : Type u} [CommRing R] [CommRing Q] {T : R} {W : Ideal R} {n : ℕ}
    {v v' : dilatation T W n →+* Q}
    (h : ∀ r, v (algebraMap R (dilatation T W n) r) = v' (algebraMap R (dilatation T W n) r))
    (hT : v (algebraMap R (dilatation T W n) T) ∈ nonZeroDivisors Q) : v = v' := by
  refine RingHom.ext fun z => ?_
  obtain ⟨x, hx⟩ := z
  refine Algebra.adjoin_induction (p := fun x hx => v ⟨x, hx⟩ = v' ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨w, hw, rfl⟩
    have key : (algebraMap R (dilatation T W n) T) ^ n *
        ⟨_, Algebra.subset_adjoin ⟨w, hw, rfl⟩⟩ = algebraMap R (dilatation T W n) w := by
      apply Subtype.ext
      show (algebraMap R (Localization.Away T) T) ^ n *
          (algebraMap R (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n) =
        algebraMap R (Localization.Away T) w
      rw [mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    have e1 := congrArg v key
    have e2 := congrArg v' key
    rw [map_mul, map_pow] at e1 e2
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hT n)).mp ?_
    rw [e1, h w, ← e2, ← h T]
  · intro r
    exact h r
  · intro x y hx hy ihx ihy
    show v (⟨x, hx⟩ + ⟨y, hy⟩) = v' (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  · intro x y hx hy ihx ihy
    show v (⟨x, hx⟩ * ⟨y, hy⟩) = v' (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

theorem exists_lift_of_smooth (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) {h : MvPolynomial (Fin S.L) k} (hh : h ∈ S.quotientIdealA)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (y : S.DilatationPolynomialRing h →ₐ[k] HahnRing κ) :
    ∃ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
      (IsLocalization.Away.lift _ hu).comp φ = (y : S.DilatationPolynomialRing h →+* HahnRing κ) := by
  obtain ⟨φ', hC', hX', hsm, hsurj⟩ := hL62.1 h hh
  have hT : φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) ∈
      nonZeroDivisors (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
    rw [hL.1]
    apply IsLocalization.map_nonZeroDivisors_le
      (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    refine ⟨_, ?_, rfl⟩
    have e : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by
      simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable]
    rw [e]
    exact MvPolynomial.isRegular_X.mem_nonZeroDivisors
  have hD : φ.comp MvPolynomial.C = φ'.comp MvPolynomial.C := by
    refine dilatation_ringHom_ext (fun r => ?_) hT
    have hloc := IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.rename Sum.inl h))
      (j := ((φ.comp MvPolynomial.C).comp
        (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))))
      (k := ((φ'.comp MvPolynomial.C).comp
        (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))))
      (RingHom.ext fun p => by
        simp only [RingHom.comp_apply]
        rw [hL.1 p, hC' p])
    exact RingHom.congr_fun hloc r
  have hφ : φ = φ' := MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun hD r)
    (fun j => (hL.2 j).trans (hX' j).symm)
  subst hφ
  obtain ⟨ξ', hξ'⟩ := HahnSeriesPoints.exists_lift_of_smooth (A := S.DilatationPolynomialRing h)
    (B := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) hSL hκ φ hsm hsurj
    y.toRingHom
  let ξ₀ : S.ParameterRing →+* HahnRing κ :=
    ξ'.comp (algebraMap S.ParameterRing
      (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
  have hcomm : ∀ c : k, ξ₀ (algebraMap k S.ParameterRing c) = algebraMap k (HahnRing κ) c := by
    intro c
    have e1 : algebraMap S.ParameterRing
        (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
        (algebraMap k S.ParameterRing c) = φ (algebraMap k (S.DilatationPolynomialRing h) c) :=
      (IsScalarTower.algebraMap_apply k S.ParameterRing
        (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) c).symm.trans
        (S.map_algebraMap_of_chart hL c).symm
    calc ξ₀ (algebraMap k S.ParameterRing c)
        = ξ' (φ (algebraMap k (S.DilatationPolynomialRing h) c)) := congrArg ξ' e1
      _ = y (algebraMap k (S.DilatationPolynomialRing h) c) := RingHom.congr_fun hξ' _
      _ = algebraMap k (HahnRing κ) c := y.commutes c
  let ξ : S.ParameterRing →ₐ[k] HahnRing κ := ⟨ξ₀, hcomm⟩
  have hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) :=
    (IsLocalization.Away.algebraMap_isUnit _).map ξ'
  refine ⟨ξ, hu, ?_⟩
  refine Eq.trans ?_ hξ'
  refine congrArg (fun f => RingHom.comp f φ) ?_
  exact IsLocalization.lift_unique _ fun p => rfl

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
