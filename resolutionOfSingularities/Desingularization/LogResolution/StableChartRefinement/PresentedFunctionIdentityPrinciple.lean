import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.HenselianFunctions.HenselianFunctionOverconvergence
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfAction
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace IsPresentedFunction
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

section
variable {K : Type u} [Field K]

noncomputable def subfieldEquivInSubring {γ : Subfield K} {R : Subring K} (h : γ.toSubring ≤ R) : γ ≃+* groundIn γ R where
  toFun c := ⟨⟨c, h c.2⟩, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isGround_groundIn_iff {γ : Subfield K} {R : Subring K} (h : γ.toSubring ≤ R) : IsGround (groundIn γ R) ↔ IsFFiniteSubfield γ :=
  ⟨RingEquivTransfer.of_ringEquiv (subfieldEquivInSubring h).symm, RingEquivTransfer.of_ringEquiv (subfieldEquivInSubring h)⟩

theorem isGround_groundPolynomial_iff {γ : Subfield K} {R : Subring K} (h : γ.toSubring ≤ R) (e : ℕ) : IsGround (groundPolynomial γ R e) ↔ IsFFiniteSubfield γ :=
  (isGround_map_iff _ (C_injective _ _)).trans (isGround_groundIn_iff h)

theorem isGround_groundSubalgebra_iff {k : Type u} [Field k] [Algebra k K] {γ : Subfield K} {B : Subalgebra k K} (h : ∀ c ∈ γ, c ∈ B) :
    IsGround (groundSubalgebra γ B) ↔ IsFFiniteSubfield γ := isGround_groundIn_iff (γ := γ) (R := B.toSubring) h

theorem isFFiniteSubfield_of_frobenius_finite {γ : Subfield K} (p : ℕ) [hp : Fact p.Prime] [CharP γ p] (h : (frobenius γ p).Finite) : IsFFiniteSubfield γ := by
  have hc : ringChar γ = p := ringChar.eq γ p
  obtain ⟨s, hs⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite (p := p) (k := γ) h
  exact ⟨Field.toIsField γ, hc ▸ hp.out, s, fun c => hc ▸ hs c⟩

theorem isFFiniteSubfield_of_expChar_frobenius_finite {γ : Subfield K} (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : ∃ _ : ExpChar γ (ringExpChar K), (frobenius γ (ringExpChar K)).Finite) : IsFFiniteSubfield γ := by
  obtain ⟨_, h⟩ := h
  have hq : ringExpChar K = p := ringExpChar.eq K p
  haveI : CharP γ p := (γ.subtype.charP_iff_charP p).2 inferInstance
  refine isFFiniteSubfield_of_frobenius_finite p ?_
  convert h <;> exact hq.symm

theorem mem_groundPolynomial_iff {γ : Subfield K} {R : Subring K} {e : ℕ} {x : MvPolynomial (Fin e) R} :
    x ∈ groundPolynomial γ R e ↔ ∃ r : R, (r : K) ∈ γ ∧ C r = x := Iff.rfl

variable {F : Type u} [NormedField F] {γ : Subfield K} {R : Subring K}

theorem groundPolynomial_iff_overField (hγ : IsFFiniteSubfield γ) (h : γ.toSubring ≤ R) {e : ℕ} [Algebra γ (MvPolynomial (Fin e) R)]
    (ha : ∀ c : γ, algebraMap γ (MvPolynomial (Fin e) R) c = C ⟨c, h c.2⟩) {I : Ideal (MvPolynomial (Fin e) R)}
    {f : (MvPolynomial (Fin e) R →+* F) → F} {a} : IsPresentedFunctionWithResidue (groundPolynomial γ R e) I f a ↔ HenselianFunctions.IsPresentedFunctionWithResidue γ I f a :=
  ⟨overField_of_ground_le_range γ (by rintro _ ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, ha _⟩),
    of_overField_of_range_le_ground (κ := γ) ((isGround_groundPolynomial_iff h e).2 hγ) fun c => ⟨⟨c, h c.2⟩, c.2, (ha c).symm⟩⟩

theorem groundIn_iff_overField (hγ : IsFFiniteSubfield γ) (h : γ.toSubring ≤ R) [Algebra γ R] (ha : ∀ c : γ, (algebraMap γ R c : K) = c)
    {I : Ideal R} {f : (R →+* F) → F} {a} : IsPresentedFunctionWithResidue (groundIn γ R) I f a ↔ HenselianFunctions.IsPresentedFunctionWithResidue γ I f a :=
  ⟨overField_of_ground_le_range (A := R) γ (fun r hr => ⟨⟨r, hr⟩, Subtype.ext (ha _)⟩),
    of_overField_of_range_le_ground (κ := γ) ((isGround_groundIn_iff h).2 hγ) fun c => by show (algebraMap γ R c : K) ∈ γ; rw [ha]; exact c.2⟩

theorem isGround_groundPolynomial_of_map_C {R' : Subring K} (h : γ.toSubring ≤ R) (h' : R ≤ R') {e e' : ℕ}
    (φ : MvPolynomial (Fin e) R →+* MvPolynomial (Fin e') R') (hφ : ∀ r, φ (C r) = C (Subring.inclusion h' r)) :
    IsGround (groundPolynomial γ R e) → IsGround (groundPolynomial γ R' e') ∧ ∀ c ∈ groundPolynomial γ R e, φ c ∈ groundPolynomial γ R' e' :=
  fun hg => ⟨(isGround_groundPolynomial_iff (h.trans h') e').2 ((isGround_groundPolynomial_iff h e).1 hg), by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨Subring.inclusion h' r, hr, (hφ r).symm⟩⟩

theorem isGroundLinked_groundPolynomial_groundIn {R' : Subring K} (h : γ.toSubring ≤ R) (h' : γ.toSubring ≤ R') {e : ℕ}
    {I : Ideal (MvPolynomial (Fin e) R')} {T : (MvPolynomial (Fin e) R' →+* F) → (R →+* F)}
    {τ : R →+* MvPolynomial (Fin e) R' ⧸ I}
    (hτ : ∀ c : γ, τ ⟨c, h c.2⟩ = Ideal.Quotient.mk I (C ⟨c, h' c.2⟩))
    (hl : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : γ, ‖T π ⟨c, h c.2⟩ - π (C ⟨c, h' c.2⟩)‖ ≤ θ) :
    IsGroundLinked _ F (groundPolynomial γ R' e) I (groundIn γ R) T τ := fun hg => by
  refine ⟨(isGround_groundPolynomial_iff h' e).2 ((isGround_groundIn_iff h).1 hg),
    (((groundIn γ R').equivMapOfInjective C (C_injective _ _)).toRingHom.comp (subfieldEquivInSubring h').toRingHom).comp
      (subfieldEquivInSubring h).symm.toRingHom,
    (((subfieldEquivInSubring h).symm.trans (subfieldEquivInSubring h')).trans ((groundIn γ R').equivMapOfInjective C (C_injective _ _))).surjective,
    fun c => hτ ⟨c.1, c.2⟩, fun π hπ => ?_⟩
  obtain ⟨θ, h1, h2⟩ := hl π hπ
  exact ⟨θ, h1, fun c => h2 ⟨c.1, c.2⟩⟩
end

theorem isGroundLinked_of_ringEquiv {A B F κ : Type u} [CommRing A] [CommRing B] [NormedField F] [Field κ] {g : Subring A} {g' : Subring B}
    {I : Ideal A} {T : (A →+* F) → (B →+* F)} {τ : B →+* A ⧸ I} (e : κ ≃+* g) (e' : κ ≃+* g')
    (hτ : ∀ c, τ (e' c) = Ideal.Quotient.mk I (e c))
    (hl : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ θ : ℝ, θ < 1 ∧ ∀ c, ‖T π (e' c) - π (e c)‖ ≤ θ) : IsGroundLinked A F g I g' T τ := fun hg => by
  refine ⟨RingEquivTransfer.of_ringEquiv (e'.symm.trans e) hg, (e'.symm.trans e).toRingHom, (e'.symm.trans e).surjective, fun c => ?_,
    fun π hπ => ?_⟩
  · simpa using hτ (e'.symm c)
  · obtain ⟨θ, h1, h2⟩ := hl π hπ
    exact ⟨θ, h1, fun c => by simpa using h2 (e'.symm c)⟩

theorem groundPolynomial_of_overField {K F κ : Type u} [Field K] [NormedField F] [Field κ] [Algebra κ K] {v : Valuation K ℝ≥0}
    [Algebra κ v.integer] (hc : ∀ c : κ, ((algebraMap κ v.integer c : v.integer) : K) = algebraMap κ K c)
    {γ : Subfield K} (hγ : IsFFiniteSubfield γ) (hle : γ.toSubring ≤ v.integer) (hr : ∀ c : κ, algebraMap κ K c ∈ γ) {e : ℕ}
    {f : (MvPolynomial (Fin e) v.integer →+* F) → F} {a} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ (Desingularization.LogResolution.ThickLocalUniformization.smallConstantsIdeal v e) f a) :
    IsPresentedFunctionWithResidue (groundPolynomial γ v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f a :=
  of_overField_of_range_le_ground (κ := κ) ((isGround_groundPolynomial_iff hle e).2 hγ)
    (fun c => ⟨algebraMap κ v.integer c, by show (_ : K) ∈ γ; rw [Subring.subtype_apply, hc]; exact hr c, rfl⟩) hf

theorem mem_henselValues_iff {Ω : Type u} [NormedField Ω] {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) {R : Subring Ω} (h : κ.toSubring ≤ R) {x : Ω} :
    x ∈ Desingularization.LogResolution.ThickLocalUniformization.henselValues κ R ↔ ∃ f a₀, IsPresentedFunctionWithResidue (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) f a₀ ∧ x = f R.subtype := by
  letI := Desingularization.LogResolution.ThickLocalUniformization.algebraOfLE h
  constructor
  · rintro ⟨_, f, a, hf, hx⟩
    exact ⟨f, a, (groundIn_iff_overField hκ h fun _ => rfl).2 hf, hx⟩
  · rintro ⟨f, a, hf, hx⟩
    exact ⟨h, f, a, (groundIn_iff_overField hκ h fun _ => rfl).1 hf, hx⟩

theorem exists_field_algebra_ground_le_range {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (g : Subring R) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra κ R), IsGround g → ∀ x ∈ g, ∃ c, algebraMap κ R c = x := by
  by_cases h : IsGround g
  · exact ⟨g, h.1.toField, g.subtype.toAlgebra, fun _ x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  · exact ⟨ULift.{u} (ZMod p), inferInstance,
      ((ZMod.castHom dvd_rfl R).comp (ULift.ringEquiv (R := ZMod p)).toRingHom).toAlgebra, fun h' => (h h').elim⟩

theorem isPresentedFunctionWithResidue_of_isGround {A F : Type u} [CommRing A] [NormedField F] {g : Subring A} {I : Ideal A} (κ : Type u) [Field κ]
    [Algebra κ A] (hr : IsGround g → ∀ x ∈ g, ∃ c, algebraMap κ A c = x) {f : (A →+* F) → F} {a : A}
    (hf : IsPresentedFunctionWithResidue g I f a) : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a := by
  by_cases h : IsGround g
  · exact overField_of_ground_le_range κ (hr h) hf
  · exact overField_of_isHenselianFunctionWithResidue κ ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf)

end IsPresentedFunction
open Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem presentedFunction_identityPrinciple : PresentedFunctionIdentityPrinciple.{u} := by
  intro p _ K F _ _ _ _ _ _ v R g D t h P hP
  haveI : CharP R p := inferInstance
  obtain ⟨κ, _, _, hκ⟩ := exists_field_algebra_ground_le_range p g
  obtain ⟨h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.henselFunctionIdentityPrinciple p κ K F v R D t h P hP
  have hp : ∀ e, IsGround (g.map (C : R →+* MvPolynomial (Fin e) R)) →
      ∀ x ∈ g.map (C : R →+* MvPolynomial (Fin e) R), ∃ c, algebraMap κ _ c = x := by
    rintro e hg _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := hκ ((isGround_map_iff _ (C_injective _ _)).1 hg) x hx
    exact ⟨c, rfl⟩
  exact ⟨fun m hm f ⟨a, hf⟩ => h1 m hm f ⟨a, isPresentedFunctionWithResidue_of_isGround κ hκ hf⟩,
    fun e s r hr hs hG f ⟨a, hf⟩ => h2 e s r hr hs hG f ⟨a, isPresentedFunctionWithResidue_of_isGround κ (hp e) hf⟩,
    fun e s ν h0 h1 hG f ⟨a, hf⟩ => h3 e s ν h0 h1 hG f ⟨a, isPresentedFunctionWithResidue_of_isGround κ (hp e) hf⟩⟩

theorem IsPresentedFunction.eq_of_eq_at_gaussPoint (p : ℕ) [Fact p.Prime] {K F : Type u} [Field K] [CharP K p] [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] {v : Valuation K ℝ≥0} {R : Subring K} {g : Subring R} {D : ℕ} {t : Fin D → K}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p v R t) (P : K →+* F) (hP : ∀ f, ‖P f‖₊ = v f) {e : ℕ} (s₀ : Fin e → F) (ν : K) (h0 : ν ≠ 0)
    (h1 : v ν ≤ 1) (hs : Desingularization.HenselianFunctions.IsGaussPoint (P.comp v.integer.subtype) s₀) {f f' : (MvPolynomial (Fin e) R →+* F) → F}
    (hf : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f) (hf' : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f')
    (hz : f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) fun i => P ν * s₀ i) = f' (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) fun i => P ν * s₀ i)) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = f' π := fun π hπ => by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hf'
  have := (presentedFunction_identityPrinciple p K F v R g D t h P hP).2.2 e s₀ ν h0 h1 hs _ ⟨_, add ha (neg hb)⟩
    (by rw [hz]; ring) π hπ
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def PresentedFunctionDescendsToCharts : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (γ : Subfield K), (∀ c ∈ γ, c ≠ 0 → v c = 1) →
  ∀ (h0 : γ.toSubring ≤ v.integer) (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  (e : ℕ) (f : (MvPolynomial (Fin e) v.integer →+* F) → F),
  (∃ a₀, @HenselianFunctions.IsPresentedFunctionWithResidue γ _ _ _ ((C : _ →+* MvPolynomial (Fin e) v.integer).comp (Subring.inclusion h0)).toAlgebra
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) F _ f a₀) →
  ∀ (P₀ : v.integer →+* F) (s₀ : Fin e → F) (θ : ℝ≥0) (ϖ : v.integer),
  (∀ r : v.integer, ‖P₀ r‖₊ = v (r : K)) → Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀ → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖₊ ≤ θ → θ < v (ϖ : K) →
  (∃ r : K, r ≠ 0 ∧ v r < 1) →
  ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : v.integer, ρ < v (ν : K) → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
    ∀ (R : Subring K) (hR : R ≤ v.integer) (hγR : γ.toSubring ≤ R), (↑S : Set K) ⊆ R →
      ∃ f' : (MvPolynomial (Fin e) R →+* F) → F,
        @HenselianFunctions.IsPresentedFunctionWithResidue γ _ _ _ ((C : _ →+* MvPolynomial (Fin e) R).comp (Subring.inclusion hγR)).toAlgebra
          (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) F _ f' 0 ∧
        ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
          f (Desingularization.HenselianFunctions.evalPoint P s) = P ϖ * f' (Desingularization.HenselianFunctions.evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

theorem presentedFunctionOverconvergence_of_descendsToCharts (hO : PresentedFunctionDescendsToCharts.{u}) : PresentedFunctionOverconvergence.{u} := by
  intro K _ v γ hγ F _ _ _ _ e f ⟨a, hf⟩ P₀ s₀ θ ϖ h1 h2 h3 h4 h5
  have h0 : γ.toSubring ≤ v.integer := fun c hc => by
    by_cases h0 : c = 0
    · subst h0; exact v.integer.zero_mem
    · exact (hγ c hc h0).le
  by_cases hF : IsFFiniteSubfield γ
  · letI := ((C : _ →+* MvPolynomial (Fin e) v.integer).comp (Subring.inclusion h0)).toAlgebra
    obtain ⟨ρ, hρ, h⟩ := hO K v γ hγ h0 F e f ⟨a, (groundPolynomial_iff_overField hF h0 fun _ => rfl).1 hf⟩ P₀ s₀ θ ϖ h1 h2 h3 h4 h5
    refine ⟨ρ, hρ, fun ν hν => ?_⟩
    obtain ⟨S, hS, h⟩ := h ν hν
    refine ⟨S, hS, fun R hR hγR hSR => ?_⟩
    obtain ⟨f', hf', h⟩ := h R hR hγR hSR
    letI := ((C : _ →+* MvPolynomial (Fin e) R).comp (Subring.inclusion hγR)).toAlgebra
    exact ⟨f', (groundPolynomial_iff_overField hF hγR fun _ => rfl).2 hf', h⟩
  · obtain ⟨ρ, hρ, h⟩ := Desingularization.HenselianFunctions.henselianFunctionOverconvergence_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms K v F e f
      ⟨a, (iff_isHenselianFunctionWithResidue_of_not_isGround fun h' => hF ((isGround_groundPolynomial_iff h0 e).1 h')).1 hf⟩ P₀ s₀ θ ϖ h1 h2 h3 h4 h5
    refine ⟨ρ, hρ, fun ν hν => ?_⟩
    obtain ⟨S, hS, h⟩ := h ν hν
    refine ⟨S, hS, fun R hR _ hSR => ?_⟩
    obtain ⟨f', hf', h⟩ := h R hR hSR
    exact ⟨f', of_isHenselianFunctionWithResidue hf', h⟩

end Desingularization.LogResolution.PushedBall
