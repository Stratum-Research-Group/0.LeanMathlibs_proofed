import Desingularization.LogResolution.HahnFieldEmbeddings.LocalizationNormBounds
import Desingularization.LogResolution.StableChartRefinement.TorusActionEqualizer
import Desingularization.LogResolution.StableChartRefinement.HenselizationOverSeries
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

structure ContainsChartGenerators (Y : PushedValuationWithFamilies X) (A : Subalgebra k Ω) : Prop where
  r2 : ∀ r : centerSubring X.C₂, secondChartRingHom Y r ∈ A
  nu : secondChartRingHom Y X.ν₂ / Y.u ∈ A
  c : ∀ i, Y.c i ∈ A

variable {A : Subalgebra k Ω}

def centerRingHom (hA : ContainsChartGenerators Y A) : centerSubring X.C₂ →+* A := (secondChartRingHom Y).codRestrict A hA.r2

def letterVarValue (hA : ContainsChartGenerators Y A) (i : Fin X.e) : A := ⟨secondChartRingHom Y X.ν₂ / Y.u * Y.c i, mul_mem hA.nu (hA.c i)⟩

def evalHom (hA : ContainsChartGenerators Y A) : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* A := eval₂Hom (centerRingHom hA) (letterVarValue hA)

def pulledPointFunction (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ false (χ.comp (evalHom hA)) b

theorem comp_evalHom (hA : ContainsChartGenerators Y A) (χ : A →+* Ω) :
    χ.comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (χ.comp (centerRingHom hA)) (fun i => χ (letterVarValue hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]

theorem pulledPointFunction_isPresentedFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (pulledPointFunction hA b) (evalHom hA (MvPolynomial.C ⟨b.1, centerRing_firstChart_le_secondChart X b.2⟩)) := by
  have hF := (X.h₂ false).hf b ⟨b.1, centerRing_firstChart_le_secondChart X b.2⟩ rfl
  have hgr : (if false = true then X.Θ else X.Θi).gr = groundComapSubfield κg K := by rw [if_neg (by simp)]; exact X.grΘ.2.1
  rw [hgr] at hF
  have hρ : ∀ r : centerSubring X.C₂, ((r : K) : Ω) ∈ κg → secondChartRingHom Y r ∈ Y.pushedGround := fun r hr => by
    rw [secondChartRingHom_apply]; exact ⟨_, hr, rfl⟩
  have hκA : ∀ c ∈ Y.pushedGround, c ∈ A := by
    rintro _ ⟨c, hc, rfl⟩
    have := hA.r2 ⟨⟨c, X.mem_of_mem_ground _ hc⟩, mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hc⟩
    rwa [secondChartRingHom_apply] at this
  refine IsPresentedFunction.comp_ringHom (evalHom hA) ?_ (fun _ => ⟨(IsPresentedFunction.isGround_groundSubalgebra_iff hκA).2 (isFFiniteSubfield_of_isCenterOfFiniteType Z.chart_isCenterOfFiniteType), ?_⟩) hF
  swap
  · rintro _ ⟨r, hr, rfl⟩
    show ((evalHom hA (MvPolynomial.C r) : A) : Ω) ∈ Y.pushedGround
    have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
    rw [e]; exact hρ r hr
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e ≤ (normLtOneIdeal A).comap (evalHom hA) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show evalHom hA (MvPolynomial.C r) ∈ normLtOneIdeal A
    refine Ideal.subset_span ?_
    show ‖((evalHom hA (MvPolynomial.C r) : A) : Ω)‖ < 1
    have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
    rw [e, secondChartRingHom_eq_extendedPoint Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [normValuation_apply] at this; exact_mod_cast this
    exact norm_extendedPoint_lt_one Z (centerRing_secondChart_le_thirdChart X r.2) hr'
  exact hle hx

theorem pulledPointFunction_apply_val (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    pulledPointFunction hA b (A.val : A →+* Ω) = X.T₂ false (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalHom, centerRingHom, Desingularization.HenselianFunctions.evalPoint]
    · intro i; simp [evalHom, letterVarValue, Desingularization.HenselianFunctions.evalPoint]; ring
  show X.T₂ false _ b = _
  rw [e]

theorem symm_apply_embedding (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAutomorphism Z g) (f : adjoinTuple K ![Y.u]) :
    g.symm (Y.Q f) = Y.Θp.g.symm (Y.Q f) := by
  have hQ : Y.Q f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) :=
    Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f, rfl⟩)
  have hy : Y.Θp.g.symm (Y.Q f) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) := by
    rw [← Y.Θp.hens_eq] at hQ
    obtain ⟨y, hy, hyQ⟩ := hQ
    rw [← hyQ, AlgEquiv.symm_apply_apply]; exact hy
  have e := StableToricRefinement.eq_on_henselizationOver_of_isometry g Y.Θp.g hg.1 Y.Θp.iso _ (fun f hf => hg.2.1 f hf) _ hy
  rw [AlgEquiv.apply_symm_apply] at e
  rw [AlgEquiv.symm_apply_eq, e]

theorem pulledPointFunction_apply_val_eq_symm (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAutomorphism Z g) (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    pulledPointFunction hA b (A.val : A →+* Ω) = g.symm (Z.Qb ⟨((b : K) : Ω), mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X b.2))⟩) := by
  let f' : adjoinTuple K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩
  have hQ : Z.Qb ⟨((b : K) : Ω), mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X b.2))⟩ = Y.Q f' := Z.Qb_Q f' _ rfl
  have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).2
  rw [pulledPointFunction_apply_val, hQ, symm_apply_embedding Z g hg f', hΘ]

end
end Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
