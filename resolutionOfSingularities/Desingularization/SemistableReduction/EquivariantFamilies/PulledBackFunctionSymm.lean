import Desingularization.SemistableReduction.EquivariantFamilies.UnitNormHenselianFunctions
import Desingularization.SemistableReduction.StableCharts.StabilityInHenselization
import Desingularization.SemistableReduction.StableCharts.ExtendToAdjoinFormalFlow
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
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

def pulledBackFunction (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ false (χ.comp (evalScaledTranslations hA)) b

theorem comp_evalScaledTranslations (hA : ContainsPushedGenerators Y A) (χ : A →+* Ω) :
    χ.comp (evalScaledTranslations hA) = Desingularization.HenselianFunctions.evalPoint (χ.comp (chartSubringHom hA)) (fun i => χ (scaledTranslation hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalScaledTranslations, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalScaledTranslations, Desingularization.HenselianFunctions.evalPoint]

theorem isHenselianFunctionWithResidue_pulledBackFunction [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) (pulledBackFunction hA b) (evalScaledTranslations hA (MvPolynomial.C ⟨b.1, firstChart_le_secondChart X b.2⟩)) := by
  refine isHenselianFunctionWithResidue_comp (idealNormLtOne A) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e) (evalScaledTranslations hA) ?_ _ _ ((X.h₂ false).hf b _ rfl)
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
    pulledBackFunction hA b (A.val : A →+* Ω) = X.T₂ false (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (evalScaledTranslations hA) = Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalScaledTranslations, chartSubringHom, Desingularization.HenselianFunctions.evalPoint]
    · intro i; simp [evalScaledTranslations, scaledTranslation, Desingularization.HenselianFunctions.evalPoint]; ring
  show X.T₂ false _ b = _
  rw [e]

theorem symm_embedding_eq_thetaPlus_symm (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAut Z g) (f : adjoinTuple K ![Y.u]) :
    g.symm (Y.Q f) = Y.Θp.g.symm (Y.Q f) := by
  have hQ : Y.Q f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) :=
    LawPowerSeries.mem_henselization_of_mem ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f, rfl⟩)
  have hy : Y.Θp.g.symm (Y.Q f) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) := by
    rw [← Y.Θp.hens_eq] at hQ
    obtain ⟨y, hy, hyQ⟩ := hQ
    rw [← hyQ, AlgEquiv.symm_apply_apply]; exact hy
  have e := StableToricRefinement.eqOn_henselization_of_eqOn g Y.Θp.g hg.1 Y.Θp.iso _ (fun f hf => hg.2.1 f hf) _ hy
  rw [AlgEquiv.apply_symm_apply] at e
  rw [AlgEquiv.symm_apply_eq, e]

theorem pulledBackFunction_val_eq_symm_extendedEmbedding (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAut Z g) (hA : ContainsPushedGenerators Y A) (b : chartSubring X.C₁) :
    pulledBackFunction hA b (A.val : A →+* Ω) = g.symm (Z.Qb ⟨((b : K) : Ω), mem_adjoinTuple_of_mem_thirdChart Z (secondChart_le_thirdChart X (firstChart_le_secondChart X b.2))⟩) := by
  let f' : adjoinTuple K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩
  have hQ : Z.Qb ⟨((b : K) : Ω), mem_adjoinTuple_of_mem_thirdChart Z (secondChart_le_thirdChart X (firstChart_le_secondChart X b.2))⟩ = Y.Q f' := Z.Qb_Q f' _ rfl
  have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).2
  rw [pulledBackFunction_val_eq_secondExtensionMap, hQ, symm_embedding_eq_thetaPlus_symm Z g hg f', hΘ]

end
end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
