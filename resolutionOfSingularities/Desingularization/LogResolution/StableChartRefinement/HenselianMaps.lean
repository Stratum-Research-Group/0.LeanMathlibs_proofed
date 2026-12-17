import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction
section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ B' B₀' B'' B₀'' : Type u} [CommRing B] [CommRing B₀] [CommRing B'] [CommRing B₀']
  [CommRing B''] [CommRing B₀''] {g : Subring B} {g' : Subring B'} {g'' : Subring B''}

def IsHenselianMap (g : Subring B) (g' : Subring B') (J : Ideal B) (J' : Ideal B') (κ : B₀ →+* B) (κ' : B₀' →+* B')
    (Ξ : (B →+* F) → (B' →+* F)) : Prop :=
  ∃ τ : B' →+* B ⧸ J, (∀ b a, Ideal.Quotient.mk J a = τ b → IsPresentedFunctionWithResidue g J (fun π => Ξ π b) a) ∧
    (∀ b ∈ J', τ b = 0) ∧ (∀ c, ∃ c', τ (κ' c) = Ideal.Quotient.mk J (κ c')) ∧ (J = ⊤ ∨ IsGroundLinked B F g J g' Ξ τ)

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem not_isAdmissible_top {π : B →+* F} : ¬ Desingularization.HenselianFunctions.IsAdmissible (⊤ : Ideal B) π := fun h => by
  simpa using h.2 1 trivial

omit [IsAlgClosed F] in
theorem isPresentedFunctionWithResidue_top (f : (B →+* F) → F) (a : B) : IsPresentedFunctionWithResidue g ⊤ f a :=
  Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const a) fun _ h => (not_isAdmissible_top h).elim

omit [IsAlgClosed F] in
theorem isPresentedFunctionWithResidue_comp_of_isGroundLinked {J : Ideal B} {J' : Ideal B'} {Ξ : (B →+* F) → (B' →+* F)} {τ : B' →+* B ⧸ J}
    (h1 : ∀ b a, Ideal.Quotient.mk J a = τ b → IsPresentedFunctionWithResidue g J (fun π => Ξ π b) a) (h2 : ∀ b ∈ J', τ b = 0)
    (h4 : J = ⊤ ∨ IsGroundLinked B F g J g' Ξ τ) (f : (B' →+* F) → F) (b : B') (a : B) (hf : IsPresentedFunctionWithResidue g' J' f b)
    (ha : Ideal.Quotient.mk J a = τ b) : IsPresentedFunctionWithResidue g J (fun π => f (Ξ π)) a := by
  rcases h4 with rfl | h4
  · exact isPresentedFunctionWithResidue_top _ _
  · exact (presentedFunctionComp B' g' J' Ξ τ h4 h1 h2).2 f b a hf ha

variable {J : Ideal B} {J' : Ideal B'} {J'' : Ideal B''} {κ : B₀ →+* B} {κ' : B₀' →+* B'} {κ'' : B₀'' →+* B''}
  {Ξ : (B →+* F) → (B' →+* F)} {Ξ' : (B' →+* F) → (B'' →+* F)}

theorem isPresentedFunction_comp_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) {f : (B' →+* F) → F} (hf : IsPresentedFunction g' J' f) :
    IsPresentedFunction g J (fun π => f (Ξ π)) := by
  obtain ⟨τ, h1, h2, -, h4⟩ := hΞ
  obtain ⟨b, hb⟩ := hf
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, isPresentedFunctionWithResidue_comp_of_isGroundLinked h1 h2 h4 f b a hb ha⟩

theorem isPresentedFunction_apply_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (b : B') : IsPresentedFunction g J (fun π => Ξ π b) := by
  obtain ⟨τ, h1, -, -⟩ := hΞ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, h1 b a ha⟩

theorem exists_isPresentedFunctionWithResidue_apply_const (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (c : B₀') :
    ∃ c', IsPresentedFunctionWithResidue g J (fun π => Ξ π (κ' c)) (κ c') := by
  obtain ⟨τ, h1, -, h3, -⟩ := hΞ
  obtain ⟨c', hc'⟩ := h3 c
  exact ⟨c', h1 _ _ hc'.symm⟩

theorem isGround_and_exists_near_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (hg : IsGround g') {π : B →+* F} (hπ : Desingularization.HenselianFunctions.IsAdmissible J π) :
    IsGround g ∧ ∃ ι : g' →+* g, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g', ‖Ξ π c - π (ι c)‖ ≤ θ := by
  obtain ⟨τ, -, -, -, rfl | h4⟩ := hΞ
  · exact (not_isAdmissible_top hπ).elim
  obtain ⟨h, ι, -, -, hl⟩ := h4 hg
  exact ⟨h, ι, hl π hπ⟩

theorem isHenselianMap_comp (h : IsHenselianMap g g' J J' κ κ' Ξ) (h' : IsHenselianMap g' g'' J' J'' κ' κ'' Ξ') :
    IsHenselianMap g g'' J J'' κ κ'' (fun π => Ξ' (Ξ π)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  obtain ⟨τ', h1', h2', h3', h4'⟩ := h'
  refine ⟨(Ideal.Quotient.lift J' τ h2).comp τ', fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (τ' b)
    refine isPresentedFunctionWithResidue_comp_of_isGroundLinked h1 h2 h4 (fun π' => Ξ' π' b) a' a (h1' b a' ha') ?_
    rw [ha, RingHom.comp_apply, ← ha', Ideal.Quotient.lift_mk]
  · rw [RingHom.comp_apply, h2' b hb, map_zero]
  · obtain ⟨c', hc'⟩ := h3' c
    obtain ⟨c'', hc''⟩ := h3 c'
    exact ⟨c'', by rw [RingHom.comp_apply, hc', Ideal.Quotient.lift_mk, hc'']⟩
  · rcases h4 with h4 | h4
    · exact Or.inl h4
    rcases h4' with rfl | h4'
    · left
      have := h2 1 trivial
      rw [map_one, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem] at this
      exact (Ideal.eq_top_iff_one J).2 this
    refine Or.inr fun hg => ?_
    obtain ⟨hg', ι', hs', hτ', hl'⟩ := h4' hg
    obtain ⟨hg0, ι, hs, hτ, hl⟩ := h4 hg'
    refine ⟨hg0, ι.comp ι', hs.comp hs', fun c => ?_, fun π hπ => ?_⟩
    · rw [RingHom.comp_apply, hτ', Ideal.Quotient.lift_mk, hτ]; rfl
    · obtain ⟨θ, hθ, hb⟩ := hl π hπ
      obtain ⟨θ', hθ', hb'⟩ := hl' _ (isAdmissible_apply_of_forall h1 h2 π hπ)
      refine ⟨max θ' θ, max_lt hθ' hθ, fun c => ?_⟩
      have := IsUltrametricDist.norm_add_le_max (Ξ' (Ξ π) c - Ξ π (ι' c)) (Ξ π (ι' c) - π (ι (ι' c)))
      rw [sub_add_sub_cancel] at this
      exact this.trans (max_le_max (hb' c) (hb _))

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isGround_map [Nontrivial B] (φ : B' →+* B) (hg : IsGround g') : IsGround (g'.map φ) := by
  letI : Field g' := hg.1.toField
  have hi : Function.Injective (φ.restrict g' (g'.map φ) fun x hx => ⟨x, hx, rfl⟩) := RingHom.injective _
  refine RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective _ ⟨hi, ?_⟩) hg
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem isHenselianMap_comp_ringHom (φ : B' →+* B) (hJ : ∀ b ∈ J', φ b ∈ J) (hκ : ∀ c, ∃ c', φ (κ' c) = κ c')
    (hg : g'.map φ = g) : IsHenselianMap g g' J J' κ κ' (fun π : B →+* F => π.comp φ) := by
  subst hg
  refine ⟨(Ideal.Quotient.mk J).comp φ, fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · exact of_sub_mem (const (I := J) (F := F) (φ b)) (Ideal.Quotient.eq.1 ha.symm)
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hJ b hb
  · obtain ⟨c', hc'⟩ := hκ c
    exact ⟨c', by rw [RingHom.comp_apply, hc']⟩
  · by_cases hJt : J = ⊤
    · exact Or.inl hJt
    haveI : Nontrivial B := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      exact hJt (Subsingleton.elim _ _)
    refine Or.inr fun hg => ⟨isGround_map φ hg, φ.restrict g' (g'.map φ) fun x hx => ⟨x, hx, rfl⟩, ?_, fun c => rfl,
      fun π _ => ⟨0, zero_lt_one, fun c => by
        show ‖π (φ c) - π (φ c)‖ ≤ 0
        simp⟩⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
