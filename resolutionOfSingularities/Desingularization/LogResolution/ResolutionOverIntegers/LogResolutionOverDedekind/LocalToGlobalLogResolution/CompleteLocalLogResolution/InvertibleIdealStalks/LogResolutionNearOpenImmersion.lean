import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.LocalResolutionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.RegularPowerSeriesRings
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace AffineChartReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) : stalkIdeal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have : stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
    unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
    exact iSup_subtype'
  rw [this, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ]

theorem isSncIdealFamily_map {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    (e : O ≃+* O') (P : Ideal O) {ι : Type} (H : ι → Ideal O) (h : IsSncIdealFamily O P H) :
    IsSncIdealFamily O' (P.map e) (fun j => (H j).map e) := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := h
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, n, fun k => e (z k), b, a, ⟨?_, ?_⟩, ?_, ?_, h1, h2, h3⟩
  · rw [show (Set.range fun k => e (z k)) = e '' Set.range z from Set.range_comp e z, ← Ideal.map_span, hz.1,
      map_ringEquiv_maximalIdeal]
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hz.2
  · rw [hP, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]
  · intro j
    show Ideal.map e (H j) = _
    rw [hH j, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]

theorem isInvertibleAt_of_not_mem_support {T : Scheme.{u}} (I : T.IdealSheafData) (y : T) (hy : y ∉ (I.support : Set T)) : IsInvertibleAt I y := by
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem y
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hU, Scheme.mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨f, hf, hyf⟩ := hy
  have hu : IsUnit (T.presheaf.germ U.1 y hU f) := by
    rw [← Scheme.mem_basicOpen]; exact hyf
  have htop : stalkIdeal I y = ⊤ := by
    rw [stalkIdeal_eq_map_germ I y U hU]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu
  exact ⟨1, one_mem _, by rw [htop, Ideal.span_singleton_one]⟩

theorem appLE_fromSpec {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W)
    (e : (⊤ : (Spec Γ(Y, W)).Opens) ≤ hW.fromSpec ⁻¹ᵁ W) :
    hW.fromSpec.appLE W ⊤ e = (Scheme.ΓSpecIso Γ(Y, W)).inv := by
  rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  convert (Spec Γ(Y, W)).presheaf.map_id _

theorem comap_fromSpec {Y : Scheme.{u}} (I : Y.IdealSheafData) (U : Y.affineOpens) :
    I.comap U.2.fromSpec = Desingularization.Blowup.specIdealSheaf (I.ideal U) := by
  have e : (⊤ : (Spec Γ(Y, U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.2.fromSpec U ⟨⊤, isAffineOpen_top _⟩ e,
    Desingularization.Blowup.specIdealSheaf_ideal_top, appLE_fromSpec U.2 e]
  rfl

theorem comap_fromSpec_eq_idealSheafSpanSingleton {Y : Scheme.{u}} (I : Y.IdealSheafData) (U : Y.affineOpens) (r : Γ(Y, U.1))
    (h : I.ideal U = Ideal.span {r}) : I.comap U.2.fromSpec = idealSheafSpanSingleton r := by
  rw [comap_fromSpec, h]; rfl

theorem hasLogResolutionNear_of_openImmersion {V Y : Scheme.{u}} (h : V ⟶ Y) [IsOpenImmersion h] (E : Y.IdealSheafData) {ι : Type}
    (dd : ι → Y.IdealSheafData) (v : V) (hv : HasLogResolutionNear V (E.comap h) (comapFamily dd h) v) : HasLogResolutionNear Y E dd (h.base v) := by
  obtain ⟨W, j, _, ⟨x, hx⟩, hL⟩ := hv
  refine ⟨W, j ≫ h, inferInstance, ⟨x, by rw [← hx]; exact Scheme.Hom.comp_apply _ _ _⟩, ?_⟩
  have e1 : (E.comap h).comap j = E.comap (j ≫ h) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
  have e2 : comapFamily (comapFamily dd h) j = comapFamily dd (j ≫ h) := funext fun i => (Scheme.IdealSheafData.comap_comp _ _ _).symm
  rw [e1, e2] at hL
  exact hL

theorem exists_affine_chart_span_singleton {Y : Scheme.{u}} (E : Y.IdealSheafData) (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E) {c : ℕ}
    (dd : Fin c → Y.IdealSheafData) (y : Y)
    (hd : ∀ j, ∃ (U : Y.affineOpens) (f : Γ(Y, U.1)), y ∈ U.1 ∧ (dd j).ideal U = Ideal.span {f}) :
    ∃ (U : Y.affineOpens) (π : Γ(Y, U.1)) (h : Fin c → Γ(Y, U.1)), y ∈ U.1 ∧ π ∈ nonZeroDivisors Γ(Y, U.1) ∧
      E.ideal U = Ideal.span {π} ∧ ∀ j, (dd j).ideal U = Ideal.span {h j} := by
  obtain ⟨U0, π0, hy0, hπ0, hE0⟩ := hE y
  choose Uj fj hyj hj using hd
  let W : Y.Opens := U0.1 ⊓ ⨅ j, (Uj j).1
  have hyW : y ∈ W := by
    refine ⟨hy0, ?_⟩
    show y ∈ (((⨅ j, (Uj j).1 : Y.Opens)) : Set Y)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 hyj
  obtain ⟨f, hfW, hyf⟩ := U0.2.exists_basicOpen_le (⟨y, hyW⟩ : W) hy0
  have hle : ∀ j, Y.affineBasicOpen f ≤ Uj j := fun j => show Y.basicOpen f ≤ (Uj j).1 from fun x hx => by
    have h2 : x ∈ (((⨅ j, (Uj j).1 : Y.Opens)) : Set Y) := (hfW hx).2
    rw [TopologicalSpace.Opens.coe_iInf] at h2
    exact Set.mem_iInter.1 h2 j
  refine ⟨Y.affineBasicOpen f, Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op π0,
    fun j => Y.presheaf.map (homOfLE (hle j)).op (fj j), hyf, ?_, ?_, fun j => ?_⟩
  · letI := (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have := U0.2.isLocalization_of_eq_basicOpen f (homOfLE (Y.basicOpen_le f)) rfl
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers f) Γ(Y, Y.basicOpen f)
      (Submonoid.mem_map_of_mem (algebraMap Γ(Y, U0.1) Γ(Y, Y.basicOpen f)) hπ0)
  · rw [← E.map_ideal (Y.affineBasicOpen_le f), hE0, Ideal.map_span, Set.image_singleton]
    try rfl
  · rw [← (dd j).map_ideal (hle j), hj j, Ideal.map_span, Set.image_singleton]
    try rfl

theorem exists_surjective_polynomialRing_vars_eq (κ : Type u) [Field κ] (m : ℕ) {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m)))
    [LocallyOfFiniteType f] (U : Y.affineOpens) {c : ℕ} (h : Fin c → Γ(Y, U.1)) :
    ∃ (N : ℕ) (φ : PolynomialRingOverPowerSeries κ m N →+* Γ(Y, U.1)) (col : Fin c → Fin N), Function.Surjective φ ∧ Function.Injective col ∧
      (∀ j, φ (MvPolynomial.X (col j)) = h j) ∧ ∀ (i : Fin m) (E : Y.IdealSheafData),
      (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m)})).comap f ≤ E → φ (parameter κ N i) ∈ E.ideal U := by
  obtain ⟨N0, φ0, hφ0, ht0⟩ := exists_presentation_of_affineOpen κ m f U
  let φ : PolynomialRingOverPowerSeries κ m (N0 + c) →+* Γ(Y, U.1) :=
    MvPolynomial.eval₂Hom (φ0.comp MvPolynomial.C) (Fin.append (fun i => φ0 (MvPolynomial.X i)) h)
  have hc : φ.comp (MvPolynomial.rename (Fin.castAdd c)).toRingHom = φ0 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨N0 + c, φ, Fin.natAdd N0, fun b => ?_, fun a b hab => by simpa [Fin.ext_iff] using hab, fun j => ?_,
    fun i E hE => ?_⟩
  · obtain ⟨q, rfl⟩ := hφ0 b
    exact ⟨MvPolynomial.rename (Fin.castAdd c) q, by rw [← hc]; rfl⟩
  · simp [φ]
  · have : φ (parameter κ (N0 + c) i) = φ0 (parameter κ N0 i) := by simp [φ, parameter]
    rw [this]
    exact ht0 i E hE

theorem isSncIdealFamily_localization_of_isSncAt {Y : Scheme.{u}} (U : Y.affineOpens) (Q : PrimeSpectrum Γ(Y, U.1)) (E : Y.IdealSheafData)
    (r : Γ(Y, U.1)) (hr : E.ideal U = Ideal.span {r}) (hrQ : r ∉ Q.asIdeal) {c : ℕ} (dd : Fin c → Y.IdealSheafData)
    (h : Fin c → Γ(Y, U.1)) (hh : ∀ j, (dd j).ideal U = Ideal.span {h j}) (hG : IsSncAt E dd (U.2.fromSpec Q)) :
    IsSncIdealFamily (Localization.AtPrime Q.asIdeal) ⊤
      (fun j => Ideal.span {algebraMap Γ(Y, U.1) (Localization.AtPrime Q.asIdeal) (h j)}) := by
  have hy : U.2.fromSpec Q ∈ U.1 := by
    have : U.2.fromSpec Q ∈ Set.range U.2.fromSpec := ⟨_, rfl⟩
    rwa [U.2.range_fromSpec] at this
  letI A : Algebra Γ(Y, U.1) (Y.presheaf.stalk (U.2.fromSpec Q)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨U.2.fromSpec Q, hy⟩ : U.1)
  haveI hl : IsLocalization Q.asIdeal.primeCompl (Y.presheaf.stalk (U.2.fromSpec Q)) :=
    U.2.isLocalization_stalk' Q hy
  let e' := IsLocalization.algEquiv Q.asIdeal.primeCompl (Y.presheaf.stalk (U.2.fromSpec Q))
    (Localization.AtPrime Q.asIdeal)
  let e : Y.presheaf.stalk (U.2.fromSpec Q) ≃+* Localization.AtPrime Q.asIdeal := e'.toRingEquiv
  have he : ∀ s : Γ(Y, U.1), e ((Y.presheaf.germ U.1 _ hy).hom s) =
      algebraMap Γ(Y, U.1) (Localization.AtPrime Q.asIdeal) s := fun s => e'.commutes s
  have hst : ∀ (I : Y.IdealSheafData) (s : Γ(Y, U.1)), I.ideal U = Ideal.span {s} →
      (stalkIdeal I (U.2.fromSpec Q)).map e =
        Ideal.span {algebraMap Γ(Y, U.1) (Localization.AtPrime Q.asIdeal) s} := by
    intro I s hs
    rw [stalkIdeal_eq_map_germ I _ U hy, hs, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, he]
  unfold IsSncAt at hG
  have h0 := isSncIdealFamily_map e _ _ hG
  rw [hst E r hr] at h0
  simp only [hst _ _ (hh _)] at h0
  have hu : Ideal.span {algebraMap Γ(Y, U.1) (Localization.AtPrime Q.asIdeal) r} = ⊤ :=
    Ideal.span_singleton_eq_top.2 (IsLocalization.map_units _ (⟨r, hrQ⟩ : Q.asIdeal.primeCompl))
  rwa [hu] at h0

theorem prodElkikIdealWithVars_not_le (p : ℕ) [Fact p.Prime] (hU : ElkikIdealWithVarsNotLeOfRegular.{u} p) (κ : Type u) [Field κ] [CharP κ p]
    (hκ : (frobenius κ p).Finite) (m N : ℕ) {B : Type u} [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B)
    (hφ : Function.Surjective φ) {c : ℕ} (x : Fin c → PolynomialRingOverPowerSeries κ m N) (Q : Ideal B) [Q.IsPrime]
    (hS : IsSncIdealFamily (Localization.AtPrime Q) ⊤ (fun j => Ideal.span {algebraMap B (Localization.AtPrime Q) (φ (x j))})) :
    ¬ prodElkikIdealWithVars φ x ≤ Q := by
  obtain ⟨hN, hreg, -, D, v, -, hv⟩ := JacobianCriterion.ambientRingsRegularWithPBasis (p := p) κ hκ m N
  have : CharP (PowerSeriesRing κ m) p := charP_of_injective_algebraMap (algebraMap κ (PowerSeriesRing κ m)).injective p
  have : CharP (PolynomialRingOverPowerSeries κ m N) p := inferInstance
  have hr : IsRegularLocalRing (Localization.AtPrime (Q.comap φ)) :=
    hreg _ ((Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance))
  have hc := hU (PolynomialRingOverPowerSeries κ m N) B D _ hv φ hφ c x Q hr hS
  intro hle
  unfold prodElkikIdealWithVars at hle
  obtain ⟨I, -, hI⟩ := (Ideal.IsPrime.prod_le inferInstance).1 hle
  exact hc I hI

end AffineChartReduction

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
