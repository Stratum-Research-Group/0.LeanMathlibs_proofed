import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkRange.GermInjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.PulledFractions
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {Y Z : Scheme.{u}} (σ : Y ⟶ Z) (gr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Z)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions (x : Y) : Set (Y.presheaf.stalk x) :=
  {s | ∃ U ∈ gr.St, ∃ hx : x ∈ σ ⁻¹ᵁ U.1, ∃ (l : ℤ) (g₁ g₂ : Γ(Z, U.1)), g₁ ∈ gr.wt U l ∧ g₂ ∈ gr.wt U l ∧
    Y.presheaf.germ (σ ⁻¹ᵁ U.1) x hx (σ.app U.1 g₂) ≠ 0 ∧
    s * Y.presheaf.germ (σ ⁻¹ᵁ U.1) x hx (σ.app U.1 g₂) = Y.presheaf.germ (σ ⁻¹ᵁ U.1) x hx (σ.app U.1 g₁)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions {P : Y.Opens} (𝒜 : ℤ → AddSubgroup Γ(Y, P)) (x : Y) (hx : x ∈ P) : Set (Y.presheaf.stalk x) :=
  {s | ∃ (l : ℤ) (a b : Γ(Y, P)), a ∈ 𝒜 l ∧ b ∈ 𝒜 l ∧ Y.presheaf.germ P x hx b ≠ 0 ∧
    s * Y.presheaf.germ P x hx b = Y.presheaf.germ P x hx a}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.isDomain_stalk_of_affineOpen (V : Y.affineOpens) (x : Y) (hx : x ∈ V.1) [IsDomain Γ(Y, V.1)] :
    IsDomain (Y.presheaf.stalk x) := by
  let := Y.presheaf.algebra_section_stalk (U := V.1) ⟨x, hx⟩
  have := V.2.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Y.presheaf.stalk x)
    (M := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (Ideal.primeCompl_le_nonZeroDivisors _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.exists_pow_mul_eq_of_mem_grade {P : Y.Opens} (hP : IsAffineOpen P) (𝒜 : ℤ → AddSubgroup Γ(Y, P)) (hi : DirectSum.IsInternal 𝒜)
    (hm : SetLike.GradedMonoid 𝒜) {b : Γ(Y, P)} (hb : b ∈ 𝒜 0) (𝒢 : ℤ → AddSubgroup Γ(Y, Y.basicOpen b))
    (hi' : DirectSum.IsInternal 𝒢) (hm' : SetLike.GradedMonoid 𝒢)
    (hres : ∀ l, ∀ a ∈ 𝒜 l, Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a ∈ 𝒢 l) {l : ℤ}
    {G : Γ(Y, Y.basicOpen b)} (hG : G ∈ 𝒢 l) : ∃ (n : ℕ) (a : Γ(Y, P)), a ∈ 𝒜 l ∧
      G * (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n =
        Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal 𝒜 hi hm
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal 𝒢 hi' hm'
  have := hP.isLocalization_basicOpen b
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := Γ(Y, Y.basicOpen b)) b G
  refine ⟨n, GradedRing.proj 𝒜 l a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 a l, ?_⟩
  have hmem : G * (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n ∈ 𝒢 l := by
    have := SetLike.mul_mem_graded hG (SetLike.pow_mem_graded n (hres 0 b hb))
    simpa using this
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map 𝒜 𝒢 (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom (fun j x hx => hres j x hx) a l
  have e2 : (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom a =
      G * (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n := ha.symm
  rw [e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒢 hmem l, if_pos rfl] at e
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions_subset_localFractions {P : Y.Opens} (hP : IsAffineOpen P) (𝒜 : ℤ → AddSubgroup Γ(Y, P)) (hi : DirectSum.IsInternal 𝒜)
    (hm : SetLike.GradedMonoid 𝒜) {x : Y} (hxP : x ∈ P) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt σ gr 𝒜 x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions σ gr x ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions 𝒜 x hxP := by
  rintro s ⟨U, hU, hx, l, g₁, g₂, hg₁, hg₂, hne, heq⟩
  obtain ⟨b, hb, hxb, hbU, 𝒢, hi', hm', -, hres, hpull, -⟩ := hL U hU hx
  obtain ⟨n₁, a₁, ha₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.exists_pow_mul_eq_of_mem_grade hP 𝒜 hi hm hb 𝒢 hi' hm' hres (hpull l g₁ hg₁)
  obtain ⟨n₂, a₂, ha₂, e₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.exists_pow_mul_eq_of_mem_grade hP 𝒜 hi hm hb 𝒢 hi' hm' hres (hpull l g₂ hg₂)
  have gb : IsUnit (Y.presheaf.germ P x hxP b) := (Y.mem_basicOpen b x hxP).mp hxb
  have k : ∀ (n : ℕ) (a : Γ(Y, P)) (g : Γ(Z, U.1)),
      Y.presheaf.map (homOfLE hbU).op (σ.app U.1 g) * (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n =
        Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a →
      Y.presheaf.germ P x hxP a =
        Y.presheaf.germ (σ ⁻¹ᵁ U.1) x hx (σ.app U.1 g) * Y.presheaf.germ P x hxP b ^ n := by
    intro n a g e
    have := congrArg (Y.presheaf.germ (Y.basicOpen b) x hxb) e
    rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at this
    exact this.symm
  have k₁ := k n₁ a₁ g₁ e₁
  have k₂ := k n₂ a₂ g₂ e₂
  refine ⟨l, a₁ * b ^ n₂, a₂ * b ^ n₁, ?_, ?_, ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded ha₁ (SetLike.pow_mem_graded n₂ hb)
  · simpa using SetLike.mul_mem_graded ha₂ (SetLike.pow_mem_graded n₁ hb)
  · rw [map_mul, map_pow, k₂, mul_assoc]
    intro h0
    exact hne (((gb.pow _).mul (gb.pow _)).mul_left_eq_zero.mp h0)
  · rw [map_mul, map_mul, map_pow, map_pow, k₁, k₂]
    linear_combination (Y.presheaf.germ P x hxP b ^ n₂ * Y.presheaf.germ P x hxP b ^ n₁) * heq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.exists_homogeneous_ratio {S T : Type u} [CommRing S] [CommRing T] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
    (𝒯 : ℤ → AddSubgroup T) [GradedRing 𝒯] (φ : S →+* T) (hφ : ∀ j, ∀ x ∈ 𝒮 j, φ x ∈ 𝒯 j) {l : ℤ} {A : T}
    (hA : A ∈ 𝒯 l) {g₁ g₂ : S} (hne : φ g₂ ≠ 0) (heq : A * φ g₂ = φ g₁) :
    ∃ m : ℤ, φ (GradedRing.proj 𝒮 m g₂) ≠ 0 ∧
      A * φ (GradedRing.proj 𝒮 m g₂) = φ (GradedRing.proj 𝒮 (l + m) g₁) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℤ, φ (GradedRing.proj 𝒮 m g₂) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒮 g₂, map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  refine ⟨m, hm, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map 𝒮 𝒯 φ hφ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map 𝒮 𝒯 φ hφ, ← heq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left 𝒯 hA, add_sub_cancel_left]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions_subset_pulledFractions (hgr : gr.IsGradedCover) {P : Y.Opens} (hP : IsAffineOpen P) (𝒜 : ℤ → AddSubgroup Γ(Y, P))
    {x : Y} (hxP : x ∈ P) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt σ gr 𝒜 x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions 𝒜 x hxP ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions σ gr x := by
  rintro s ⟨l, a, c, ha, hc, hne, heq⟩
  obtain ⟨U, hU, hx⟩ : ∃ U ∈ gr.St, x ∈ σ ⁻¹ᵁ U.1 := by
    obtain ⟨U, hU, h⟩ := hgr.1 (σ x)
    exact ⟨U, hU, h⟩
  obtain ⟨b, -, hxb, hbU, 𝒢, hi', hm', hdom, hres, hpull, hbir⟩ := hL U hU hx
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal 𝒢 hi' hm'
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal (gr.wt U) (hgr.2.2.1 U hU).1 (hgr.2.2.1 U hU).2
  let φ : Γ(Z, U.1) →+* Γ(Y, Y.basicOpen b) := (σ.app U.1 ≫ Y.presheaf.map (homOfLE hbU).op).hom
  have hφ : ∀ j, ∀ g ∈ gr.wt U j, φ g ∈ 𝒢 j := fun j g hg => hpull j g hg
  let D : Y.affineOpens := ⟨Y.basicOpen b, hP.basicOpen b⟩
  haveI : IsDomain Γ(Y, D.1) := hdom
  haveI : IsDomain (Y.presheaf.stalk x) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.isDomain_stalk_of_affineOpen D x hxb
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkRange.germ_injective_of_isDomain D x hxb
  let β : Γ(Z, U.1) → Y.presheaf.stalk x := fun g => Y.presheaf.germ (σ ⁻¹ᵁ U.1) x hx (σ.app U.1 g)
  have hβ : ∀ g, Y.presheaf.germ (Y.basicOpen b) x hxb (φ g) = β g := fun g =>
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hγ : ∀ t : Γ(Y, P), Y.presheaf.germ (Y.basicOpen b) x hxb
      (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op t) = Y.presheaf.germ P x hxP t := fun t =>
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have step : ∀ t ∈ 𝒜 l, (∀ l', ∀ t' ∈ 𝒜 l', Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op t' ∈ 𝒢 l') →
      ∃ (m : ℤ) (G₁ G₂ : Γ(Z, U.1)), G₁ ∈ gr.wt U (l + m) ∧ G₂ ∈ gr.wt U m ∧ β G₂ ≠ 0 ∧
        Y.presheaf.germ P x hxP t * β G₂ = β G₁ := by
    intro t ht hres'
    obtain ⟨g₁, g₂, hne₂, heq₂⟩ := hbir (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op t)
    obtain ⟨m, hm0, hmeq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.exists_homogeneous_ratio (gr.wt U) 𝒢 φ hφ (hres' l t ht) (g₁ := g₁) (g₂ := g₂) hne₂ heq₂
    refine ⟨m, _, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem _ g₁ (l + m), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem _ g₂ m, ?_, ?_⟩
    · rw [← hβ]; intro h0; exact hm0 (hinj (by rw [h0, map_zero]))
    · have := congrArg (Y.presheaf.germ (Y.basicOpen b) x hxb) hmeq
      rwa [map_mul, hγ, hβ, hβ] at this
  obtain ⟨m, G₁, G₂, hG₁, hG₂, hG0, eA⟩ := step a ha hres
  obtain ⟨m', H₁, H₂, hH₁, hH₂, hH0, eC⟩ := step c hc hres
  refine ⟨U, hU, hx, l + m + m', G₁ * H₂, G₂ * H₁, ?_, ?_, ?_, ?_⟩
  · exact SetLike.mul_mem_graded hG₁ hH₂
  · have := SetLike.mul_mem_graded hG₂ hH₁
    rwa [show m + (l + m') = l + m + m' by ring] at this
  · rw [map_mul, map_mul]
    change β G₂ * β H₁ ≠ 0
    rw [← eC]
    exact mul_ne_zero hG0 (mul_ne_zero hne hH0)
  · rw [map_mul, map_mul, map_mul, map_mul]
    change s * (β G₂ * β H₁) = β G₁ * β H₂
    rw [← eA, ← eC]
    linear_combination (β G₂ * β H₂) * heq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions_eq_localFractions (hgr : gr.IsGradedCover) {P : Y.Opens} (hP : IsAffineOpen P) (𝒜 : ℤ → AddSubgroup Γ(Y, P))
    (hi : DirectSum.IsInternal 𝒜) (hm : SetLike.GradedMonoid 𝒜) {x : Y} (hxP : x ∈ P) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt σ gr 𝒜 x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions σ gr x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions 𝒜 x hxP :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions_subset_localFractions σ gr hP 𝒜 hi hm hxP hL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.localFractions_subset_pulledFractions σ gr hgr hP 𝒜 hxP hL)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.PulledFractions
