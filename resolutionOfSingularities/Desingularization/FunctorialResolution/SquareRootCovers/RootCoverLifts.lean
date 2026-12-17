import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ClosedFibre
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.CoverRelations
import Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity
namespace Desingularization.FunctorialResolution.SquareRootCovers.RootCoverLifts
universe u

section

open MvPolynomial AddMonoidAlgebra

section

variable {B : Type u} [CommRing B] {r : ℕ} (l : Fin r → B) {T : Type u} [CommRing T]

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift (f : B →+* T) (u t : Fin r → T) (ht : ∀ D, IsUnit (t D)) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r →+* T :=
  IsLocalization.Away.lift (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r))
    (g := eval₂Hom f (Sum.elim u t)) (by
      rw [map_prod]
      exact IsUnit.prod_univ_iff.mpr fun D => by simpa using ht D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift_algebraMap (f : B →+* T) (u t : Fin r → T) (ht : ∀ D, IsUnit (t D)) (p : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) :
    _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht (algebraMap _ _ p) = eval₂Hom f (Sum.elim u t) p :=
  IsLocalization.Away.lift_eq _ _ _

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift (f : B →+* T) (u t : Fin r → T) (ht : ∀ D, IsUnit (t D))
    (hrel : ∀ D, u D ^ 2 = t D * f (l D)) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l →+* T :=
  Ideal.Quotient.lift _ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht)
    (fun a ha => RingHom.mem_ker.mp ((Ideal.span_le (I := RingHom.ker (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht))).mpr (by
      rintro _ ⟨D, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift_algebraMap]
      simp only [coe_eval₂Hom, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, Sum.elim_inl,
        Sum.elim_inr, hrel D, sub_self]) ha))

variable (f : B →+* T) (u t : Fin r → T) (ht : ∀ D, IsUnit (t D)) (hrel : ∀ D, u D ^ 2 = t D * f (l D))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_algebraMap (b : B) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift l f u t ht hrel (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b) = f b := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq]
  show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht (algebraMap _ _ (C b)) = f b
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift_algebraMap]
  simp

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_rootGenerator (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift l f u t ht hrel (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) = u D := by
  show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht (algebraMap _ _ (X (Sum.inl D))) = u D
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift_algebraMap]
  simp

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_unitGenerator (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift l f u t ht hrel (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D) = t D := by
  show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift f u t ht (algebraMap _ _ (X (Sum.inr D))) = t D
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootLocalizationLift_algebraMap]
  simp

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCover_ringHom_ext (g h : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l →+* T)
    (hB : ∀ b, g (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b) = h (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b))
    (hu : ∀ D, g (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) = h (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D)) (ht : ∀ D, g (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D) = h (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D)) : g = h := by
  refine Ideal.Quotient.ringHom_ext ?_
  refine IsLocalization.ringHom_ext (Submonoid.powers (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r))) ?_
  refine MvPolynomial.ringHom_ext (fun b => hB b) ?_
  rintro (D | D)
  · exact hu D
  · exact ht D

end

section

variable {K : Type u} [Field K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mul_inverseMonomial (D : Fin r) {c : K} (hc : c ≠ 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D c⁻¹ * _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D c = (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, single_mul_single, add_neg_cancel, inv_mul_cancel₀ hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.isUnit_scaledMonomial (D : Fin r) {c : K} (hc : c ≠ 0) : IsUnit (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D c⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  isUnit_iff_exists_inv.mpr ⟨_, _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mul_inverseMonomial D hc⟩

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_sq (D : Fin r) {c : K} (hc : c ≠ 0) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ 2 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D c⁻¹ * single 0 c := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_pow, single_mul_single, add_zero, one_pow, inv_mul_cancel₀ hc]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.prod_zpow_piSingle {M : Type*} [CommGroup M] (U : Fin r → M) (D : Fin r) (k : ℤ) :
    ∏ D', U D' ^ ((Pi.single D k : Fin r → ℤ) D') = U D ^ k := by
  rw [Finset.prod_eq_single D (fun D' _ h => by rw [Pi.single_eq_of_ne h, zpow_zero])
    (fun h => absurd (Finset.mem_univ D) h), Pi.single_eq_same]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.two_smul_piSingle_one (D : Fin r) : (2 • Pi.single D (1 : ℤ) : Fin r → ℤ) = Pi.single D 2 := by
  rw [← Pi.single_smul]
  rfl

end

section

variable {B : Type u} [CommRing B] [IsDomain B] {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K]
  {r : ℕ} (l : Fin r → B) (hl : ∀ D, l D ≠ 0)

include hl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero (D : Fin r) : algebraMap B K (l D) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (hl D)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift l ((singleZeroRingHom : K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).comp (algebraMap B K)) (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D)
    (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (algebraMap B K (l D))⁻¹) (fun D => _root_.Desingularization.FunctorialResolution.SquareRootCovers.isUnit_scaledMonomial D (_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero l hl D))
    (fun D => _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_sq D (_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero l hl D))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap (b : B) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b) = single 0 (algebraMap B K b) :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_algebraMap _ _ _ _ _ _ b

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_rootGenerator _ _ _ _ _ _ D

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (algebraMap B K (l D))⁻¹ :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_unitGenerator _ _ _ _ _ _ D

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator_inv (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (algebraMap B K (l D)) := by
  have h1 : _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D) * _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator] at h1
  have h2 := _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mul_inverseMonomial D (_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero (K := K) l hl D)
  calc _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹)
      = (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (algebraMap B K (l D)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (algebraMap B K (l D))⁻¹) *
          _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹) := by rw [mul_comm (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial _ _), h2, one_mul]
    _ = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (algebraMap B K (l D)) := by rw [mul_assoc, h1, mul_one]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl) := by
  classical
  let S : Submonoid (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) := (nonZeroDivisors B).map (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))
  have hB : ∀ b : nonZeroDivisors B,
      IsUnit (((algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S)).comp (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))) b) :=
    fun b => IsLocalization.map_units (Localization S) (⟨algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b, b, b.2, rfl⟩ : S)
  let f : K →+* Localization S := IsLocalization.lift (M := nonZeroDivisors B) hB
  have hf : ∀ b, f (algebraMap B K b) = algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S) (algebraMap B _ b) :=
    fun b => IsLocalization.lift_eq hB b
  have hU : ∀ D, IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D)) := by
    intro D
    refine (isUnit_pow_iff two_ne_zero).mp ?_
    rw [← map_pow, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq, map_mul]
    exact ((_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).map _).mul (hB ⟨l D, mem_nonZeroDivisors_of_ne_zero (hl D)⟩)
  let U : Fin r → (Localization S)ˣ := fun D => (hU D).unit
  let gU : Multiplicative (Fin r → ℤ) →* Localization S :=
    { toFun := fun n => ((∏ D, U D ^ (Multiplicative.toAdd n D) : (Localization S)ˣ) : Localization S)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hgU : ∀ n, gU (Multiplicative.ofAdd n) =
      ((∏ D, U D ^ (n D) : (Localization S)ˣ) : Localization S) := fun n => rfl
  let ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* Localization S := liftNCRingHom f gU (fun _ _ => Commute.all _ _)
  have hι : ∀ n c, ι (single n c) = f c * gU (Multiplicative.ofAdd n) := fun n c =>
    liftNC_single _ _ _ _
  have hcomp : ι.comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent l hl) = algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S) := by
    refine _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCover_ringHom_ext l _ _ (fun b => ?_) (fun D => ?_) (fun D => ?_)
    · rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap, hι, hf, hgU]
      simp
    · rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, hι, map_one, one_mul, hgU, _root_.Desingularization.FunctorialResolution.SquareRootCovers.prod_zpow_piSingle, zpow_one]
      exact (hU D).unit_spec
    · rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, hι, hgU, _root_.Desingularization.FunctorialResolution.SquareRootCovers.two_smul_piSingle_one, _root_.Desingularization.FunctorialResolution.SquareRootCovers.prod_zpow_piSingle]
      have h2 : ((U D ^ (2 : ℤ) : (Localization S)ˣ) : Localization S) =
          algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) ^ 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, (hU D).unit_spec]
      rw [h2, ← map_pow, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq, map_mul, ← hf, mul_left_comm, ← map_mul, inv_mul_cancel₀ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero l hl D),
        map_one, mul_one]
  rw [RingHom.injective_iff_map_eq_zero]
  intro x hx
  have h0 : algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (Localization S) x = 0 := by
    rw [← hcomp, RingHom.comp_apply, hx, map_zero]
  obtain ⟨⟨_, b, hb, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff S (Localization S) x).mp h0
  have := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootCover_flat l
  have hreg : IsSMulRegular (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero hb))
  refine hreg ?_
  show b • x = b • 0
  rw [smul_zero, Algebra.smul_def]
  exact hm

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.exists_rootCoverToLaurent_fraction (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    ∃ a b : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl b ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl b * y = _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl a := by
  classical
  let ψ := _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl
  let Fr : Subring (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
    { carrier := {y | ∃ a b : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l, ψ b ≠ 0 ∧ ψ b * y = ψ a}
      mul_mem' := by
        rintro y₁ y₂ ⟨a₁, b₁, h₁, e₁⟩ ⟨a₂, b₂, h₂, e₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_mul, map_mul, ← e₁, ← e₂]; ring
      one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
      add_mem' := by
        rintro y₁ y₂ ⟨a₁, b₁, h₁, e₁⟩ ⟨a₂, b₂, h₂, e₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [RingHom.map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]; ring
      zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [mul_zero, map_zero]⟩
      neg_mem' := by
        rintro y ⟨a, b, h, e⟩
        exact ⟨-a, b, h, by rw [RingHom.map_neg, ← e, mul_neg]⟩ }
  have hrange : ∀ x, ψ x ∈ Fr := fun x => ⟨x, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  have hc : ∀ c : K, (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Fr := by
    intro c
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) c
    have hb0 : algebraMap B K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (nonZeroDivisors.ne_zero hb)
    refine ⟨algebraMap B _ a, algebraMap B _ b, ?_, ?_⟩
    · show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _ ≠ 0
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap]; simpa using hb0
    · show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _ * _ = _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap, single_mul_single, add_zero, mul_div_cancel₀ _ hb0]
  have hneg : ∀ D, (single (Pi.single D (-1)) 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Fr := by
    intro D
    refine ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D * ↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹, algebraMap B _ (l D), ?_, ?_⟩
    · show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _ ≠ 0
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap]; simpa using _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_radicand_ne_zero (K := K) l hl D
    · have ht := _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator_inv (K := K) l hl D
      show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _ * _ = _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl _
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap, map_mul, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator]
      rw [show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) l hl (↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).unit⁻¹) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (algebraMap B K (l D)) from ht,
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, single_mul_single, single_mul_single]
      congr 1
      · ext i
        by_cases h : i = D
        · subst h; simp
        · simp [h]
      · ring
  have hsingle1 : ∀ n : Fin r → ℤ, (single n 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Fr := by
    intro n
    have e : (single n 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∏ D, single (Pi.single D (n D)) 1 := by
      rw [prod_single, Finset.univ_sum_single, Finset.prod_const_one]
    rw [e]
    refine Subring.prod_mem Fr (fun D _ => ?_)
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n D)
    · have hp := single_pow (R := K) (Pi.single D (1 : ℤ) : Fin r → ℤ) (1 : K) m
      rw [one_pow] at hp
      rw [hm, show (Pi.single D (m : ℤ) : Fin r → ℤ) = m • (Pi.single D (1 : ℤ) : Fin r → ℤ) by
        rw [← Pi.single_smul]; simp, ← hp]
      have hu : (single (Pi.single D (1 : ℤ)) 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Fr := by
        have := hrange (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D)
        rwa [show ψ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D from _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator l hl D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate] at this
      exact Subring.pow_mem Fr hu m
    · have hp := single_pow (R := K) (Pi.single D (-1 : ℤ) : Fin r → ℤ) (1 : K) m
      rw [one_pow] at hp
      rw [hm, show (Pi.single D (-(m : ℤ)) : Fin r → ℤ) = m • (Pi.single D (-1 : ℤ) : Fin r → ℤ) by
        rw [← Pi.single_smul]; simp, ← hp]
      exact Subring.pow_mem Fr (hneg D) m
  have hall : y ∈ Fr := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact Fr.zero_mem
    | add x y hx hy => exact Fr.add_mem hx hy
    | single n c =>
      have e : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 c * single n 1 := by
        rw [single_mul_single, zero_add, mul_one]
      rw [e]
      exact Fr.mul_mem (hc c) (hsingle1 n)
  exact hall

end

end

end Desingularization.FunctorialResolution.SquareRootCovers.RootCoverLifts
