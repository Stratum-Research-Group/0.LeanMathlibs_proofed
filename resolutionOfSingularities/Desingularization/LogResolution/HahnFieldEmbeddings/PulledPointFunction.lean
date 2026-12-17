import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
import Desingularization.LogResolution.StableChartRefinement.LiesOverThetaMap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

theorem isPresentedFunctionWithResidue_comp {A B : Type u} [CommRing A] {gA : Subring A} [CommRing B] {gB : Subring B} {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : ∀ x ∈ J, φ x ∈ I) (hgr : IsGround gB → IsGround gA ∧ ∀ c ∈ gB, φ c ∈ gA) (g : (B →+* F) → F) (b : B)
    (hg : IsPresentedFunctionWithResidue gB J g b) : IsPresentedFunctionWithResidue gA I (fun π => g (π.comp φ)) (φ b) :=
  IsPresentedFunction.comp_ringHom φ hJ hgr hg

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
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

def pulledPointFunction (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ true (χ.comp (evalHom hA)) b

theorem comp_evalHom (hA : ContainsChartGenerators Y A) (χ : A →+* Ω) :
    χ.comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (χ.comp (centerRingHom hA)) (fun i => χ (letterVarValue hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]

theorem isPresentedFunctionWithResidue_pulledPointFunction [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (pulledPointFunction hA b) (evalHom hA (MvPolynomial.C ⟨b.1, centerRing_firstChart_le_secondChart X b.2⟩)) := by
  refine isPresentedFunctionWithResidue_comp (normLtOneIdeal A) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (evalHom hA) ?_ ?_ _ _ ((X.h₂ true).hf b _ rfl)
  swap
  · intro hgB
    have hmem : ∀ c ∈ groundPolynomial (if true then X.Θ else X.Θi).gr (centerSubring X.C₂) X.e, evalHom hA c ∈ PushedBall.groundSubalgebra Y.pushedGround A := by
      rintro _ ⟨r, hr, rfl⟩
      have hr0 : (r : K) ∈ X.Θ.gr := hr
      rw [X.grΘ.1] at hr0
      have hr' : ((r : K) : Ω) ∈ κg := hr0
      show ((evalHom hA (MvPolynomial.C r) : A) : Ω) ∈ Y.pushedGround
      have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
      rw [e]
      exact ⟨⟨((r : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (r : K).2⟩, hr', rfl⟩
    refine ⟨?_, hmem⟩
    letI : Field (groundPolynomial (if true then X.Θ else X.Θi).gr (centerSubring X.C₂) X.e) := hgB.1.toField
    let f := (evalHom hA).restrict _ _ hmem
    have hsurj : Function.Surjective f := by
      rintro ⟨c, hc⟩
      have hc1 : (c : Ω) ∈ Y.pushedGround := hc
      obtain ⟨x, hx, hxc⟩ := hc1
      have hx' : (x : Ω) ∈ κg := hx
      have hx1 : (x : Ω) ∈ X.C₁.R := mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hx'
      have hxK : (x : Ω) ∈ K := X.mem_of_mem_ground _ hx'
      let r : centerSubring X.C₂ := ⟨⟨(x : Ω), hxK⟩, centerRing_firstChart_le_secondChart X hx1⟩
      have hr : (r : K) ∈ X.Θ.gr := by rw [X.grΘ.1]; exact hx'
      refine ⟨⟨MvPolynomial.C r, r, hr, rfl⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      show ((evalHom hA (MvPolynomial.C r) : A) : Ω) = c
      have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
      rw [e, ← hxc]; rfl
    exact IsPresentedFunction.RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective f ⟨f.injective, hsurj⟩) hgB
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

theorem pulledPointFunction_val_eq_secondPointMap (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    pulledPointFunction hA b (A.val : A →+* Ω) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalHom, centerRingHom, Desingularization.HenselianFunctions.evalPoint]
    · intro i; simp [evalHom, letterVarValue, Desingularization.HenselianFunctions.evalPoint]; ring
  show X.T₂ true _ b = _
  rw [e]

theorem algEquiv_extendedPoint_eq_pulledPointFunction (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (b : centerSubring X.C₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    g (Z.Qb f) = pulledPointFunction hA b (A.val : A →+* Ω) := by
  let f' : adjoinTuple K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩
  have hQb : Z.Qb f = Y.Q f' := Z.Qb_Q f' f hf.symm
  have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
    hg2 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
  have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
    rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
  rw [hQb, hgQ, hΘ, pulledPointFunction_val_eq_secondPointMap]

theorem pulledPointFunction_apply_eq_letterMove (hA : ContainsChartGenerators Y A) (χ : A →+* Ω) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩)
    (h2 : ∀ i, χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * s i) (b : centerSubring X.C₁) :
    pulledPointFunction hA b χ = X.mΘ true s (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := by
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ hπ₂).1 true s hs
  have e : χ.comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂) (fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ X.ν₂ * s i) := by
    rw [comp_evalHom]
    congr 1
    · exact RingHom.ext h1
    · funext i; exact h2 i
  show X.T₂ true _ b = _
  rw [e, ← hm]
  rfl

def toCenterSubring {f : Ω} (hf : f ∈ X.C₂.R) : centerSubring X.C₂ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ hf⟩, hf⟩

theorem ringHom_eq_of_isCentredPoint_of_eqOn_firstChart (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) (β : centerSubring X.C₂ →+* Ω)
    (h : ∀ r : centerSubring X.C₂, ((r : K) : Ω) ∈ X.C₁.R → β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (r : centerSubring X.C₂) :
    β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  obtain ⟨b, hb, hm, hrb⟩ := (X.h₂ true).le.1.2 _ r.2
  have hb2 : b ∈ X.C₂.R := centerRing_firstChart_le_secondChart X hb
  have hmem : (((toCenterSubring hb2 * r : centerSubring X.C₂) : K) : Ω) ∈ X.C₁.R := by
    show b * ((r : K) : Ω) ∈ X.C₁.R; rw [mul_comm]; exact hrb
  have e2 : β (toCenterSubring hb2) = π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ := h (toCenterSubring hb2) hb
  have hne : π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ ≠ 0 :=
    map_ne_zero_of_isMonomial X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (inv_mem_centerSubalgebraAdjoin X.C₂) π₂ hπ₂.2 _ hm
  have e3 : β (toCenterSubring hb2 * r) = π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ * π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
    rw [h _ hmem, ← map_mul]; rfl
  rw [map_mul, e2] at e3
  exact mul_left_cancel₀ hne e3

theorem norm_isCentredPoint_apply_eq_one_of_norm_eq_one (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) {h : Ω} (hh : h ∈ X.C₂.R)
    (h1 : ‖h‖ = 1) : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ = 1 := by
  have hi : h⁻¹ ∈ X.C₂.R := MonomialElements.inv_mem_centerRing_of_nnnorm_eq_one X.C₂ hh (by ext; simpa using h1)
  have h0 : h ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have e : (⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩ : centerSubalgebraSupAdjoin X.C₂ a) * ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩ = 1 := Subtype.ext (by simp [h0])
  have e2 := congrArg π₂ e
  rw [map_mul, map_one] at e2
  have a1 := (hπ₂.1 ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩).1
  have a2 := (hπ₂.1 ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩).1
  have e3 : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩‖ = 1 := by rw [← norm_mul, e2, norm_one]
  by_contra hne
  have hlt : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩‖ < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by
      rcases (norm_nonneg (π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at e3; exact absurd e3 zero_ne_one)) (by rw [one_mul]; exact a2)
  linarith

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
