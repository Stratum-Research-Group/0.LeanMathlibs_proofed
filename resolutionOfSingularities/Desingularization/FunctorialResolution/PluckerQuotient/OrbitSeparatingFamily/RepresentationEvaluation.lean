import Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.SmoothCharts
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness
open scoped TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

lemma representationEval_map {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) {D₁ D₂ : Type u} [CommRing D₁]
    [Algebra k D₁] [CommRing D₂] [Algebra k D₂] (φ : D₁ →ₐ[k] D₂) (g₀ : GL (Fin r) D₁) (u v : D₁ˣ) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (GeneralLinearGroup.map φ.toRingHom g₀) (Units.map φ.toRingHom.toMonoidHom u)
      (Units.map φ.toRingHom.toMonoidHom v) = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v).map φ := by
  unfold _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval
  rw [Matrix.map_map]
  congr 1
  funext p
  rw [Function.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rcases x with ij | ij | i
  · simp [GeneralLinearGroup.map_apply]
  · dsimp only [Sum.elim_inr, Sum.elim_inl]
    rw [← map_inv (GeneralLinearGroup.map φ.toRingHom) g₀, GeneralLinearGroup.map_apply]
    rfl
  · fin_cases i <;> simp

namespace OrbitSeparatingFamily

variable {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

lemma representationEval_mulVec_coordinateEval {f : R} (hff : d.pluckerUnitElement ∣ f) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D)
    (g g₀ : GL (Fin r) D) (u v l : Dˣ) (hf : IsUnit (σ f)) :
    (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).mulVec (fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g i) =
      fun i => ((v * l : Dˣ) : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ (weightTorus e' u * g * g₀⁻¹) i := by
  have hrep := d.isRepresentation_pluckerRepresentation D
  have hdec : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v =
      (v : D) • (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ 1 1 *
        _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation 1 u 1) := by
    have h1 := hrep.1 g₀ 1 1 u v 1
    have h2 := hrep.1 1 g₀ 1 1 v 1
    simp only [mul_one, one_mul] at h1 h2
    rw [h1, h2, hrep.2.1 v, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  have hw : ((weightTorus e' u * g : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = (diagonal fun i => (u : D) ^ e' i) * (g : Matrix (Fin r) (Fin r) D) := by
    rw [Units.val_mul, coe_weightTorus]
  rw [d.coordinateEval_mul_inv σ (weightTorus e' u * g) g₀, d.coordinateEval_weightTorus hff σ g _ u hf hw, hdec]
  have hl : (fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g i) =
      (l : D) • _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g := rfl
  rw [hl]
  funext i
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Units.val_mul]
  ring_nf
  congr 2
  funext j
  simp

private theorem aux_pointOfIdeals_of_faithfullyFlat {L : ℕ} {IB aB : Ideal (MvPolynomial (Fin L) k)} {E E' : Type u}
    [CommRing E] [CommRing E'] [Algebra k E] [Algebra k E'] [Algebra E E'] [IsScalarTower k E E']
    [Module.FaithfullyFlat E E'] (y : Fin L → E)
    (hy : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals IB aB (fun i => algebraMap E E' (y i))) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals IB aB y := by
  have hcomp : (IsScalarTower.toAlgHom k E E').comp (MvPolynomial.aeval y) =
      MvPolynomial.aeval (fun i => algebraMap E E' (y i)) := MvPolynomial.comp_aeval y _
  have hring : (MvPolynomial.aeval (fun i => algebraMap E E' (y i))).toRingHom =
      (algebraMap E E').comp (MvPolynomial.aeval y).toRingHom :=
    RingHom.ext fun p => (congrArg (fun F : MvPolynomial (Fin L) k →ₐ[k] E' => F p) hcomp).symm
  refine ⟨fun a ha => ?_, ?_⟩
  · have h0 : algebraMap E E' (MvPolynomial.aeval y a) = 0 :=
      (congrArg (fun F : MvPolynomial (Fin L) k →ₐ[k] E' => F a) hcomp).trans (hy.1 a ha)
    have hmem : MvPolynomial.aeval y a ∈ Ideal.comap (algebraMap E E') (Ideal.map (algebraMap E E') (⊥ : Ideal E)) := by
      rw [Ideal.map_bot, Ideal.mem_comap, Ideal.mem_bot]
      exact h0
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_bot] at hmem
  · have h1 := hy.2
    rw [hring, ← Ideal.map_map] at h1
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := E) (B := E') (Ideal.map (MvPolynomial.aeval y).toRingHom aB), h1,
      Ideal.comap_top]

private theorem aux_pointOfIdeals_of_localizations {L : ℕ} {IB aB : Ideal (MvPolynomial (Fin L) k)} {D : Type u}
    [CommRing D] [Algebra k D] (s : Set D) (hs : Ideal.span s = ⊤) (y : Fin L → D)
    (H : ∀ x ∈ s, _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals IB aB (fun i => algebraMap D (Localization.Away x) (y i))) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals IB aB y := by
  have hcomp : ∀ x : D, (IsScalarTower.toAlgHom k D (Localization.Away x)).comp (MvPolynomial.aeval y) =
      MvPolynomial.aeval (fun i => algebraMap D (Localization.Away x) (y i)) := fun x => MvPolynomial.comp_aeval y _
  refine ⟨fun a ha => ?_, ?_⟩
  · have key : MvPolynomial.aeval y a ∈ (⊥ : Submodule D D) := by
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ (fun x => ?_)
      have h0 : algebraMap D (Localization.Away (x : D)) (MvPolynomial.aeval y a) = 0 :=
        (congrArg (fun F : MvPolynomial (Fin L) k →ₐ[k] Localization.Away (x : D) => F a) (hcomp x)).trans ((H x x.2).1 a ha)
      obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (x : D)) (Localization.Away (x : D)) _).1 h0
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
      exact ⟨n, by rw [Submodule.mem_bot, smul_eq_mul]; exact hm0⟩
    simpa using key
  · rw [Ideal.eq_top_iff_one]
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ (fun x => ?_)
    have hring : (MvPolynomial.aeval (fun i => algebraMap D (Localization.Away (x : D)) (y i))).toRingHom =
        (algebraMap D (Localization.Away (x : D))).comp (MvPolynomial.aeval y).toRingHom :=
      RingHom.ext fun p => (congrArg (fun F : MvPolynomial (Fin L) k →ₐ[k] Localization.Away (x : D) => F p) (hcomp x)).symm
    have h1 := (H x x.2).2
    rw [hring, ← Ideal.map_map] at h1
    have h2 : (1 : Localization.Away (x : D)) ∈
        Ideal.map (algebraMap D (Localization.Away (x : D))) (Ideal.map (MvPolynomial.aeval y).toRingHom aB) := by
      rw [h1]; exact Submodule.mem_top
    obtain ⟨⟨j, m⟩, hjm⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (x : D)) (Localization.Away (x : D))).1 h2
    rw [one_mul] at hjm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (x : D)) (Localization.Away (x : D))).1 hjm
    obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff _ _).1 c.2
    obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff _ _).1 m.2
    refine ⟨n₁ + n₂, ?_⟩
    rw [smul_eq_mul, mul_one, pow_add, hn₁, hn₂, hc]
    exact Ideal.mul_mem_left _ _ j.2

private theorem aux_mulVec_map {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k))
    {D₁ D₂ : Type u} [CommRing D₁] [Algebra k D₁] [CommRing D₂] [Algebra k D₂] (φ : D₁ →ₐ[k] D₂) (g₀ : GL (Fin r) D₁)
    (u v : D₁ˣ) (b : Fin L → D₁) :
    (fun i => φ (((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v).mulVec b) i)) =
      (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (GeneralLinearGroup.map φ.toRingHom g₀) (Units.map φ.toRingHom.toMonoidHom u)
        (Units.map φ.toRingHom.toMonoidHom v)).mulVec (fun i => φ (b i)) := by
  rw [representationEval_map]
  funext i
  have hm := RingHom.map_mulVec (φ : D₁ →+* D₂) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v) b i
  rw [RingHom.coe_coe] at hm
  exact hm

private theorem aux_frame {f : R} (hff : d.pluckerUnitElement ∣ f)
    (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) {D : Type u} [CommRing D]
    [Algebra k D] (ψ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (u v : Dˣ)
    (w y : Fin d.pluckerDim → D)
    (hw : w = fun i => (pointScale ψ : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i)
    (hy : y = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).mulVec w) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) y := by
  subst hy
  subst hw
  rw [representationEval_mulVec_coordinateEval d hff (pointBase ψ) (pointFrame ψ) g₀ u v _ (isUnit_pointBase_apply ψ)]
  exact coordinatePoint_mem_image f d.pluckerPolynomial d.pluckerDetExponent hflat _ _ _ (isUnit_pointBase_apply ψ)

set_option maxHeartbeats 800000 in
theorem mem_image_representationEval_mulVec {f : R} (hff : d.pluckerUnitElement ∣ f) (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) {D : Type u} [CommRing D]
    [Algebra k D] (b : Fin d.pluckerDim → D) (g₀ : GL (Fin r) D) (u v : Dˣ)
    (hb : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) b) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) ((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).mulVec b) := by
  classical
  have hs : Ideal.span ((MvPolynomial.aeval b).toRingHom '' (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent : Set (MvPolynomial (Fin d.pluckerDim) k))) = ⊤ := hb.2
  refine aux_pointOfIdeals_of_localizations _ hs _ ?_
  rintro _ ⟨h, hh, rfl⟩
  let xq : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent :=
    Ideal.Quotient.mk (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) h
  let E := Localization.Away (MvPolynomial.aeval b h)
  let βq : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent →ₐ[k] D :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval b) (fun a ha => hb.1 a ha)
  let γ : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent →ₐ[k] E := (IsScalarTower.toAlgHom k D E).comp βq
  have hγ : IsUnit ((γ : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent →+* E) xq) :=
    IsLocalization.Away.algebraMap_isUnit (MvPolynomial.aeval b h)
  let Qh := Localization.Away xq
  let Ch := Localization.Away (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent xq)
  let lam : Qh →+* E := IsLocalization.Away.lift xq hγ
  letI : Algebra Qh E := lam.toAlgebra
  letI : Algebra Qh Ch := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  haveI : Module.FaithfullyFlat Qh Ch := localizedMap_faithfullyFlat hflat h hh
  letI iR : CommRing (E ⊗[Qh] Ch) := inferInstance
  letI iA : Algebra E (E ⊗[Qh] Ch) := inferInstance
  letI iK : Algebra k (E ⊗[Qh] Ch) := inferInstance
  have hcompat : ∀ q : Qh, algebraMap E (E ⊗[Qh] Ch) (lam q) =
      (Algebra.TensorProduct.includeRight : Ch →ₐ[Qh] (E ⊗[Qh] Ch)) (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h q) := by
    intro q
    rw [Algebra.TensorProduct.includeRight_apply]
    show (lam q) ⊗ₜ[Qh] (1 : Ch) = (1 : E) ⊗ₜ[Qh] _
    have h1 : lam q = q • (1 : E) := by rw [Algebra.smul_def, mul_one]; rfl
    have h2 : localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h q = q • (1 : Ch) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [h1, h2, TensorProduct.smul_tmul]
  have hloc : ∀ y : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent,
      localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h (algebraMap _ Qh y) =
        algebraMap _ Ch (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent y) :=
    fun y => IsLocalization.map_eq _ _
  let ψr : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →+* (E ⊗[Qh] Ch) :=
    (Algebra.TensorProduct.includeRight : Ch →ₐ[Qh] (E ⊗[Qh] Ch)).toRingHom.comp (algebraMap _ Ch)
  have hQ : ∀ y, algebraMap E (E ⊗[Qh] Ch) (γ y) = ψr (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent y) := by
    intro y
    have hl := IsLocalization.Away.lift_eq (S := Qh) xq hγ y
    change algebraMap E (E ⊗[Qh] Ch) ((γ : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent →+* E) y) = _
    rw [← hl, hcompat, hloc]
    rfl
  let ψ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] (E ⊗[Qh] Ch) :=
    { ψr with
      commutes' := fun c => by
        show ψr (algebraMap k _ c) = algebraMap k (E ⊗[Qh] Ch) c
        rw [IsScalarTower.algebraMap_apply k E (E ⊗[Qh] Ch), ← quotientAlgebraMap_algebraMap f d.pluckerPolynomial d.pluckerDetExponent c, ← hQ, AlgHom.commutes] }
  let φ : D →ₐ[k] (E ⊗[Qh] Ch) := (IsScalarTower.toAlgHom k E (E ⊗[Qh] Ch)).comp (IsScalarTower.toAlgHom k D E)
  have hpt : (fun i => φ (b i)) = fun i => (pointScale ψ : (E ⊗[Qh] Ch)) *
      _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i := by
    funext i
    have e1 := DFunLike.congr_fun (eq_frameEval ψ) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f d.pluckerPolynomial d.pluckerDetExponent i)
    rw [frameEval_coordinateValue] at e1
    rw [← e1]
    have e2 := RingHom.congr_fun (orbitMap_eq_comp (k := k) f d.pluckerPolynomial d.pluckerDetExponent) (MvPolynomial.X i)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coordinateMap_X] at e2
    rw [e2]
    have e3 := hQ (Ideal.Quotient.mk _ (MvPolynomial.X i))
    refine Eq.trans ?_ e3
    show algebraMap E (E ⊗[Qh] Ch) (algebraMap D E (b i)) = algebraMap E (E ⊗[Qh] Ch) (algebraMap D E (MvPolynomial.aeval b (MvPolynomial.X i)))
    rw [MvPolynomial.aeval_X]
  apply aux_pointOfIdeals_of_faithfullyFlat (E := E) (E' := E ⊗[Qh] Ch)
  exact d.aux_frame hff hflat ψ (GeneralLinearGroup.map φ.toRingHom g₀) (Units.map φ.toRingHom.toMonoidHom u)
    (Units.map φ.toRingHom.toMonoidHom v) (fun i => φ (b i)) _ hpt (aux_mulVec_map d.pluckerRepresentation φ g₀ u v b)

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient
