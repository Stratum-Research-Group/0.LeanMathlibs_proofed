import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentationProperties
import Desingularization.SemistableReduction.StableCharts.PointsLyingOverParameterAction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

theorem isHenselianFunctionWithResidue_comp {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : ∀ x ∈ J, φ x ∈ I) (g : (B →+* F) → F) (b : B) (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J g b) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => g (π.comp φ)) (φ b) := by
  have hc := Desingularization.HenselianFunctions.henselian_function_axioms.2.2.2 A F I
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 A F I
  refine (hc B J (fun π => π.comp φ) ((Ideal.Quotient.mk I).comp φ) ?_ ?_).2 g b (φ b) hg rfl
  · intro b' a' hab
    exact hR.2.2.1 _ _ _ (hR.1 (φ b')) (Ideal.Quotient.eq.1 hab.symm)
  · intro b' hb'
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ b' hb')

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

structure ContainsPushedGenerators (Y : PushedValuation X) (A : Subalgebra k Ω) : Prop where
  r2 : ∀ r : chartSubring X.C₂, secondChartRingHom Y r ∈ A
  nu : secondChartRingHom Y X.ν₂ / Y.u ∈ A
  c : ∀ i, Y.c i ∈ A

variable {A : Subalgebra k Ω}

def chartSubringHom (hA : ContainsPushedGenerators Y A) : chartSubring X.C₂ →+* A := (secondChartRingHom Y).codRestrict A hA.r2

def scaledTranslation (hA : ContainsPushedGenerators Y A) (i : Fin X.e) : A := ⟨secondChartRingHom Y X.ν₂ / Y.u * Y.c i, mul_mem hA.nu (hA.c i)⟩

def evalScaledTranslations (hA : ContainsPushedGenerators Y A) : MvPolynomial (Fin X.e) (chartSubring X.C₂) →+* A := eval₂Hom (chartSubringHom hA) (scaledTranslation hA)

def pulledBackFunction (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ true (χ.comp (evalScaledTranslations hA)) b

theorem comp_evalScaledTranslations (hA : ContainsPushedGenerators Y A) (χ : A →+* Ω) :
    χ.comp (evalScaledTranslations hA) = Desingularization.HenselianFunctions.evalPoint (χ.comp (chartSubringHom hA)) (fun i => χ (scaledTranslation hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalScaledTranslations, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalScaledTranslations, Desingularization.HenselianFunctions.evalPoint]

theorem isHenselianFunctionWithResidue_pulledBackFunction [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) (pulledBackFunction hA b) (evalScaledTranslations hA (MvPolynomial.C ⟨b.1, firstChart_le_secondChart X b.2⟩)) := by
  refine isHenselianFunctionWithResidue_comp (idealNormLtOne A) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e) (evalScaledTranslations hA) ?_ _ _ ((X.h₂ true).hf b _ rfl)
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e ≤ (idealNormLtOne A).comap (evalScaledTranslations hA) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show evalScaledTranslations hA (MvPolynomial.C r) ∈ idealNormLtOne A
    refine Ideal.subset_span ?_
    show ‖((evalScaledTranslations hA (MvPolynomial.C r) : A) : Ω)‖ < 1
    have e : ((evalScaledTranslations hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalScaledTranslations, chartSubringHom]
    rw [e, secondChartRingHom_eq_extendedEmbedding Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [normValuation_apply] at this; exact_mod_cast this
    exact norm_extendedEmbedding_lt_one Z (secondChart_le_thirdChart X r.2) hr'
  exact hle hx

theorem pulledBackFunction_val_eq_secondExtensionMap (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) :
    pulledBackFunction hA b (A.val : A →+* Ω) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (evalScaledTranslations hA) = Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalScaledTranslations, chartSubringHom, Desingularization.HenselianFunctions.evalPoint]
    · intro i; simp [evalScaledTranslations, scaledTranslation, Desingularization.HenselianFunctions.evalPoint]; ring
  show X.T₂ true _ b = _
  rw [e]

theorem algEquiv_extendedEmbedding_eq_pulledBackFunction (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (b : chartSubring X.C₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    g (Z.Qb f) = pulledBackFunction hA b (A.val : A →+* Ω) := by
  let f' : adjoinTuple K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩
  have hQb : Z.Qb f = Y.Q f' := Z.Qb_Q f' f hf.symm
  have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
    hg2 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
  have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
    rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
  rw [hQb, hgQ, hΘ, pulledBackFunction_val_eq_secondExtensionMap]

theorem pulledBackFunction_apply_eq_letterMove (hA : ContainsPushedGenerators Y A) (χ : A →+* Ω) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩)
    (h2 : ∀ i, χ (scaledTranslation hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_localRing_le_productChartRing X X.ν₂.2⟩ * s i) (b : chartSubring X.C₁) :
    pulledBackFunction hA b χ = X.mΘ true s (π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart)) ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ := by
  have hm := (X.mΘ_eq productChartRing_firstChart_le_secondChart (firstChart_le_productChartRing X) (secondChart_localRing_le_productChartRing X) π₂ hπ₂).1 true s hs
  have e : χ.comp (evalScaledTranslations hA) = Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) π₂) (fun i => restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) π₂ X.ν₂ * s i) := by
    rw [comp_evalScaledTranslations]
    congr 1
    · exact RingHom.ext h1
    · funext i; exact h2 i
  show X.T₂ true _ b = _
  rw [e, ← hm]
  rfl

def toChartSubring {f : Ω} (hf : f ∈ X.C₂.R) : chartSubring X.C₂ := ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₂ hf⟩, hf⟩

theorem apply_eq_centredPoint_of_eq_on_firstChart (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂) (β : chartSubring X.C₂ →+* Ω)
    (h : ∀ r : chartSubring X.C₂, ((r : K) : Ω) ∈ X.C₁.R → β r = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩) (r : chartSubring X.C₂) :
    β r = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ := by
  obtain ⟨b, hb, hm, hrb⟩ := (X.h₂ true).le.1.2 _ r.2
  have hb2 : b ∈ X.C₂.R := firstChart_le_secondChart X hb
  have hmem : (((toChartSubring hb2 * r : chartSubring X.C₂) : K) : Ω) ∈ X.C₁.R := by
    show b * ((r : K) : Ω) ∈ X.C₁.R; rw [mul_comm]; exact hrb
  have e2 : β (toChartSubring hb2) = π₂ ⟨b, secondChart_localRing_le_productChartRing X hb2⟩ := h (toChartSubring hb2) hb
  have hne : π₂ ⟨b, secondChart_localRing_le_productChartRing X hb2⟩ ≠ 0 :=
    apply_ne_zero_of_isMonomial X.C₂ (secondChart_localRing_le_productChartRing X) (inv_mem_productChartRing X.C₂) π₂ hπ₂.2 _ hm
  have e3 : β (toChartSubring hb2 * r) = π₂ ⟨b, secondChart_localRing_le_productChartRing X hb2⟩ * π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ := by
    rw [h _ hmem, ← map_mul]; rfl
  rw [map_mul, e2] at e3
  exact mul_left_cancel₀ hne e3

theorem norm_centredPoint_apply_of_norm_eq_one (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂) {h : Ω} (hh : h ∈ X.C₂.R)
    (h1 : ‖h‖ = 1) : ‖π₂ ⟨h, secondChart_localRing_le_productChartRing X hh⟩‖ = 1 := by
  have hi : h⁻¹ ∈ X.C₂.R := MonomialElements.inv_mem_localRing_of_nnnorm_eq_one X.C₂ hh (by ext; simpa using h1)
  have h0 : h ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have e : (⟨h, secondChart_localRing_le_productChartRing X hh⟩ : productChartRing X.C₂ a) * ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩ = 1 := Subtype.ext (by simp [h0])
  have e2 := congrArg π₂ e
  rw [map_mul, map_one] at e2
  have a1 := (hπ₂.1 ⟨h, secondChart_localRing_le_productChartRing X hh⟩).1
  have a2 := (hπ₂.1 ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩).1
  have e3 : ‖π₂ ⟨h, secondChart_localRing_le_productChartRing X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩‖ = 1 := by rw [← norm_mul, e2, norm_one]
  by_contra hne
  have hlt : ‖π₂ ⟨h, secondChart_localRing_le_productChartRing X hh⟩‖ < 1 := lt_of_le_of_ne a1 hne
  have hpos : 0 < ‖π₂ ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩‖ := by
    rcases (norm_nonneg (π₂ ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at e3; exact absurd e3 zero_ne_one
  have : ‖π₂ ⟨h, secondChart_localRing_le_productChartRing X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_localRing_le_productChartRing X hi⟩‖ < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) (by rw [one_mul]; exact a2)
  linarith

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
