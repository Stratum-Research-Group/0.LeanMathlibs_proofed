import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionAlgebra
import Desingularization.HenselianFunctions.HenselianFunctionFiniteFree
import Desingularization.LogResolution.ThickLocalUniformization.CharpolyRootsMonicEquation
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace IsPresentedFunction
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {g : Subring A} {I : Ideal A}

theorem isHenselianFunctionWithResidue_comp_ringHom {B : Type u} [CommRing B] {J : Ideal B} (φ : A →+* B) (hφ : ∀ x ∈ I, φ x ∈ J)
    {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a) : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J (fun π => f (π.comp φ)) (φ a) := by
  classical
  obtain ⟨p, z, hz, hfz⟩ := hf
  have hm : ∀ q : MvPolynomial (Fin p.m) A, aeval (fun i => φ (p.y₀ i)) (map φ q) = φ (aeval p.y₀ q) :=
    fun q => Desingularization.LogResolution.ThickLocalUniformization.henselValues.aeval_map_apply_eq φ p.y₀ q
  refine ⟨⟨p.m, fun i => map φ (p.G i), fun i => φ (p.y₀ i), fun i => by rw [hm]; exact hφ _ (p.hG i), ?_⟩,
    map φ z, by rw [hm, ← map_sub]; exact hφ _ hz, fun π hπ y hy => ?_⟩
  · obtain ⟨u, hu⟩ := p.hJ
    refine ⟨φ u, ?_⟩
    have : Desingularization.HenselianFunctions.jacobian (fun i => map φ (p.G i)) (fun i => φ (p.y₀ i)) = φ.mapMatrix (Desingularization.HenselianFunctions.jacobian p.G p.y₀) := by
      ext i j; simp only [Desingularization.HenselianFunctions.jacobian, pderiv_map, hm, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [this, ← RingHom.map_det, ← map_mul, ← φ.map_one, ← map_sub]
    exact hφ _ hu
  · show f (π.comp φ) = _
    rw [hfz _ ⟨fun b => hπ.1 _, fun b hb => hπ.2 _ (hφ b hb)⟩ y
      ⟨fun i => by have := hy.1 i; rwa [eval₂_map] at this, hy.2⟩, eval₂_map]

theorem comp_ringHom {B : Type u} [CommRing B] {g' : Subring B} {J : Ideal B} (φ : A →+* B) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hg : IsGround g → IsGround g' ∧ ∀ c ∈ g, φ c ∈ g') {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) :
    IsPresentedFunctionWithResidue g' J (fun π => f (π.comp φ)) (φ a) := by
  by_cases h : IsGround g
  swap
  · exact of_isHenselianFunctionWithResidue (isHenselianFunctionWithResidue_comp_ringHom φ hφ ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf))
  obtain ⟨h', hr⟩ := hg h
  letI : Field g := h.1.toField
  letI : Field g' := h'.1.toField
  exact (iff_overGroundField_of_isGround h').2 (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp (κ := g) (κ' := g') ((φ.comp g.subtype).codRestrict g' fun c => hr c c.2) φ
    (fun _ => rfl) hφ ((iff_overGroundField_of_isGround h).1 hf))

theorem isFrobeniusFinite_of_isFFiniteField {R : Type u} [Field R] (h : IsFFiniteField R) :
    haveI : Fact (ringChar R).Prime := ⟨h.2.1⟩; Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite (ringChar R) R := by
  haveI : Fact (ringChar R).Prime := ⟨h.2.1⟩
  obtain ⟨s, hs⟩ := h.2.2
  refine @Module.Finite.of_fg_top R R _ _ ((frobenius R (ringChar R)).toAlgebra).toModule ⟨s, eq_top_iff.2 fun c _ => ?_⟩
  obtain ⟨f, hf⟩ := hs c
  rw [hf]
  exact @Submodule.sum_mem R R _ _ _ ((frobenius R (ringChar R)).toAlgebra).toModule _ _ _ fun i hi =>
    @Submodule.smul_mem R R _ _ ((frobenius R (ringChar R)).toAlgebra).toModule _ _ (f i)
      (@Submodule.subset_span R R _ _ ((frobenius R (ringChar R)).toAlgebra).toModule _ _ hi)

theorem exists_taylorDatum_of_isFFiniteField {R : Type u} [Field R] (h : IsFFiniteField R) : ∃ e, Nonempty (TaylorDatum R (ringChar R) e) := by
  classical
  haveI : Fact (ringChar R).Prime := ⟨h.2.1⟩
  obtain ⟨e, s, hs⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite (ringChar R) R (isFrobeniusFinite_of_isFFiniteField h)).1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.existsUniqueTaylorMap (ringChar R) R s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  show MvPowerSeries.coeff n (T (s b)) = _
  rw [h1, map_add, MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
  · rw [if_neg h0, if_neg h0, zero_add]

variable [IsUltrametricDist F] [CompleteSpace F]

theorem isAdmissible_apply_of_forall {B : Type u} [CommRing B] {J : Ideal B} {T : (A →+* F) → (B →+* F)} {τ : B →+* A ⧸ I}
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue g I (fun π => T π b) a) (hJ : ∀ b ∈ J, τ b = 0) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → Desingularization.HenselianFunctions.IsAdmissible J (T π) := fun π hπ =>
  ⟨fun b => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
    exact (norm_sub_lt_one_and_norm_le_one (hT b a ha) π hπ).2,
   fun b hb => by simpa using (norm_sub_lt_one_and_norm_le_one (hT b 0 (by rw [hJ b hb, map_zero])) π hπ).1⟩

theorem overField_comp {κ : Type u} [Field κ] (hκ : IsFFiniteField κ) [Algebra κ A] {B : Type u} [CommRing B] [Algebra κ B] {J : Ideal B}
    {T : (A →+* F) → (B →+* F)} {τ : B →+* A ⧸ I}
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → HenselianFunctions.IsPresentedFunctionWithResidue κ I (fun π => T π b) a) (hJ : ∀ b ∈ J, τ b = 0)
    (hι : ∀ c : κ, τ (algebraMap κ B c) = Ideal.Quotient.mk I (algebraMap κ A c))
    (hl : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : κ, ‖T π (algebraMap κ B c) - π (algebraMap κ A c)‖ ≤ θ)
    {f : (B →+* F) → F} {b : B} {a : A} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ J f b) (hab : Ideal.Quotient.mk I a = τ b) :
    HenselianFunctions.IsPresentedFunctionWithResidue κ I (fun π => f (T π)) a := by
  haveI : Fact (ringChar κ).Prime := ⟨hκ.2.1⟩
  obtain ⟨e, ⟨t⟩⟩ := exists_taylorDatum_of_isFFiniteField hκ
  have hR := HenselianFunctions.RingOperations.closedUnderRingOperations_of_existsUniqueSolution (κ := κ) (I := I) (F := F) fun P π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
  refine (HenselianFunctions.PullbackClosure.henselPullbackClosed_of_existsUniqueSolution (κ := κ) (F := F) t (fun P π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ) B J T τ hT hJ (fun i => ?_)
    (fun π hπ => ⟨fun i => ?_, hl π hπ⟩)).2 f b a hf hab
  · refine hR.2.2.1 _ _ _ (hR.2.2.2.1 _ _ _ (hR.2.1 _ _ _ _ (hT _ _ (hι (t.s i)).symm)
      (hR.2.1 _ _ _ _ (hR.1 (algebraMap κ A (t.s i))) (hR.1 0)).2.2).1 fun π _ => sub_eq_add_neg _ _) (by simp)
  · simp only [RingHom.comp_apply]; ring

theorem presentedFunctionComp : PresentedFunctionComp A F g I := by
  intro B _ g' J T τ hL hT hJ
  have hadm := isAdmissible_apply_of_forall hT hJ
  refine ⟨hadm, fun f b a hf hab => ?_⟩
  by_cases h' : IsGround g'
  · obtain ⟨h, ι, hsur, hι, hl⟩ := hL h'
    letI : Field g := h.1.toField
    letI : Field g' := h'.1.toField
    letI : Algebra g' A := (g.subtype.comp ι).toAlgebra
    have hr : ∀ x ∈ g, ∃ c, algebraMap g' A c = x := fun x hx => by
      obtain ⟨c, hc⟩ := hsur ⟨x, hx⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    have hT' : ∀ b a, Ideal.Quotient.mk I a = τ b → HenselianFunctions.IsPresentedFunctionWithResidue g' I (fun π => T π b) a :=
      fun b a hb => overField_of_ground_le_range g' hr (hT b a hb)
    exact of_overField_of_range_le_ground (κ := g') h (fun c => (ι c).2) (overField_comp (κ := g') h' hT' hJ hι hl ((iff_overGroundField_of_isGround h').1 hf) hab)
  · obtain ⟨p, z, hz, hfz⟩ := (iff_isHenselianFunctionWithResidue_of_not_isGround h').1 hf
    choose y₀ hy₀ using fun i => Ideal.Quotient.mk_surjective (I := I) (τ (p.y₀ i))
    have hev : ∀ q : MvPolynomial (Fin p.m) B, MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) q = τ (aeval p.y₀ q) := by
      intro q
      rw [aeval_def, eval₂_comp_left]
      simp only [hy₀]; rfl
    obtain ⟨y, hy1, hy2⟩ := presentedFunctionImplicitRoots (g := g) (I := I) (F := F) B T τ hT p.m p.G y₀
      (fun i => by rw [hev]; exact hJ _ (p.hG i)) (by
        obtain ⟨u, hu⟩ := p.hJ
        have h1 : (Matrix.of fun i j => MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (p.G i))) =
            τ.mapMatrix (Desingularization.HenselianFunctions.jacobian p.G p.y₀) := by ext i j; simp [hev, Desingularization.HenselianFunctions.jacobian]
        have h2 := hJ _ hu
        rw [map_sub, map_mul, map_one, sub_eq_zero] at h2
        rw [h1, ← RingHom.map_det]
        exact IsUnit.of_mul_eq_one_right _ h2)
    refine congr (eval₂ T τ hT y y₀ hy1 z a (by
      rw [hev, hab, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hJ _ hz, neg_zero])) fun π hπ => ?_
    refine hfz _ (hadm π hπ) _ ⟨hy2 π hπ, fun i => ?_⟩
    have h1 := (norm_sub_lt_one_and_norm_le_one (hy1 i) π hπ).1
    have h2 := (norm_sub_lt_one_and_norm_le_one (hT (p.y₀ i) (y₀ i) (hy₀ i)) π hπ).1
    have : y π i - T π (p.y₀ i) = (y π i - π (y₀ i)) + -(T π (p.y₀ i) - π (y₀ i)) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rwa [norm_neg]))

theorem presentedFunctionFiniteExt [IsAlgClosed F] (g : Subring A) (I : Ideal A) : PresentedFunctionFiniteExt A F g I := by
  intro E _ _ _ _ f ⟨a, hf⟩
  by_cases h' : IsGround (g.map (algebraMap A E))
  swap
  · obtain ⟨N, c, h1, h2⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionFiniteFree (F := F) I E f ⟨a, (iff_isHenselianFunctionWithResidue_of_not_isGround h').1 hf⟩
    exact ⟨N, c, fun i => (h1 i).imp fun _ hc => of_isHenselianFunctionWithResidue hc, h2⟩
  haveI : Nontrivial E := by
    haveI := h'.1.nontrivial
    exact (g.map (algebraMap A E)).subtype_injective.nontrivial
  have h : IsGround g := (isGround_map_iff _ (FaithfulSMul.algebraMap_injective A E)).1 h'
  letI : Field g := h.1.toField
  letI : Algebra g E := ((algebraMap A E).comp g.subtype).toAlgebra
  haveI : IsScalarTower g A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨N, c, h1, h2⟩ := Desingularization.LogResolution.ThickLocalUniformization.forallCompleteAlgClosed_hasMonicEquationOverFiniteFree g A F I E f ⟨a, overField_of_ground_le_range g (by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩) hf⟩
  exact ⟨N, c, fun i => (h1 i).imp fun _ hc => (iff_overGroundField_of_isGround h).2 hc, h2⟩

end IsPresentedFunction

theorem presentedFunctionBasics : PresentedFunctionBasics.{u} :=
  ⟨Desingularization.HenselianFunctions.henselian_function_axioms.1, fun _ _ _ _ _ _ _ _ _ => IsPresentedFunction.presentedFunctionRingOps, fun _ _ _ _ _ _ _ _ _ => IsPresentedFunction.presentedFunctionImplicitRoots,
    fun _ _ _ _ _ _ _ _ _ => IsPresentedFunction.presentedFunctionComp⟩

end Desingularization.LogResolution.PushedBall
