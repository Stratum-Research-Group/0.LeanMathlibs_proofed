import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup

theorem dense_compl_support_of_isLocallyPrincipalNonZeroDivisor {X : Scheme.{u}} {E : X.IdealSheafData} (hE : IsLocallyPrincipalNonZeroDivisor E) :
    Dense ((E.support : Set X)ᶜ) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hxO⟩
  obtain ⟨V, e, hxV, he, hEV⟩ := hE x
  obtain ⟨h, hhO, hxh⟩ := V.2.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨x, hxO⟩ hxV
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hbot : X.basicOpen (h * e) = ⊥ := by
    rw [Scheme.basicOpen_mul]
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hzh hze
    have hzV : z ∈ V.1 := X.basicOpen_le h hzh
    have hzO : z ∈ O := hhO hzh
    have hz : z ∉ E.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hEV]
      simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not]
      exact ⟨e, Ideal.subset_span rfl, hze⟩
    exact Set.eq_empty_iff_forall_notMem.mp hne z ⟨hzO, hz⟩
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact V.2.isCompact _).2 hbot
  rw [mul_pow] at hn
  have hh : h ^ n = 0 := mem_nonZeroDivisors_iff_right.mp (pow_mem he n) _ hn
  have : X.basicOpen (h ^ n) = ⊥ := by rw [hh, Scheme.basicOpen_zero]
  rcases n with _ | n
  · simp at hh
    exact absurd hh (by
      intro h10
      have : X.basicOpen (1 : Γ(X, V.1)) = ⊥ := by rw [h10, Scheme.basicOpen_zero]
      rw [Scheme.basicOpen_of_isUnit _ isUnit_one] at this
      exact (this ▸ hxV : x ∈ (⊥ : X.Opens)))
  · rw [Scheme.basicOpen_pow X h (Nat.succ_pos n)] at this
    exact (this ▸ hxh : x ∈ (⊥ : X.Opens))

theorem eq_zero_of_germ_eq_zero {T : Scheme.{u}} (U : T.Opens) (g : Γ(T, U))
    (h : ∀ y (hy : y ∈ U), T.presheaf.germ U y hy g = 0) : g = 0 :=
  TopCat.Presheaf.section_ext T.sheaf U g 0 (fun y hy => by rw [map_zero]; exact h y hy)

theorem germ_appLE {S T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens) (U : T.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (y : T) (hy : y ∈ U) (s : Γ(S, V)) :
    T.presheaf.germ U y hy (f.appLE V U hUV s) =
      f.stalkMap y (S.presheaf.germ V (f y) (show f y ∈ V from hUV hy) s) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem exists_ideal_eq_span_of_basicOpen {T : Scheme.{u}} (I : T.IdealSheafData) (V₀ : T.affineOpens) {f : Γ(T, V₀.1)}
    (hf : f ∈ nonZeroDivisors Γ(T, V₀.1)) (hI : I.ideal V₀ = Ideal.span {f}) (r : Γ(T, V₀.1))
    (W : T.affineOpens) (hW : W.1 = T.basicOpen r) :
    ∃ f' : Γ(T, W.1), f' ∈ nonZeroDivisors Γ(T, W.1) ∧ I.ideal W = Ideal.span {f'} := by
  obtain ⟨W, hWa⟩ := W
  obtain rfl : W = T.basicOpen r := hW
  have inst := V₀.2.isLocalization_basicOpen r
  refine ⟨algebraMap Γ(T, V₀.1) Γ(T, T.basicOpen r) f,
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers r) Γ(T, T.basicOpen r) ⟨f, hf, rfl⟩, ?_⟩
  have := I.map_ideal_basicOpen V₀ r
  rw [hI, Ideal.map_span, Set.image_singleton] at this
  exact this.symm

theorem isLocallyPrincipalNonZeroDivisor_top {T : Scheme.{u}} : IsLocallyPrincipalNonZeroDivisor (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem x
  exact ⟨U, 1, hU, Submonoid.one_mem _, by simp⟩

theorem isLocallyPrincipalNonZeroDivisor_mul {T : Scheme.{u}} {I J : T.IdealSheafData} (hI : IsLocallyPrincipalNonZeroDivisor I)
    (hJ : IsLocallyPrincipalNonZeroDivisor J) : IsLocallyPrincipalNonZeroDivisor (I * J) := by
  intro x
  obtain ⟨U₁, f₁, hx₁, hf₁, hI₁⟩ := hI x
  obtain ⟨U₂, f₂, hx₂, hf₂, hJ₂⟩ := hJ x
  obtain ⟨r₁, r₂, hr, hxr⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x ⟨hx₁, hx₂⟩
  obtain ⟨g₁, hg₁, hIg⟩ := exists_ideal_eq_span_of_basicOpen I U₁ hf₁ hI₁ r₁ (T.affineBasicOpen r₁) rfl
  obtain ⟨g₂, hg₂, hJg⟩ := exists_ideal_eq_span_of_basicOpen J U₂ hf₂ hJ₂ r₂ (T.affineBasicOpen r₁) hr
  refine ⟨T.affineBasicOpen r₁, g₁ * g₂, hxr, Submonoid.mul_mem _ hg₁ hg₂, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIg, hJg, Ideal.span_singleton_mul_span_singleton]

theorem isLocallyPrincipalNonZeroDivisor_pow {T : Scheme.{u}} {I : T.IdealSheafData} (hI : IsLocallyPrincipalNonZeroDivisor I) (n : ℕ) :
    IsLocallyPrincipalNonZeroDivisor (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isLocallyPrincipalNonZeroDivisor_top
  | succ n ih => rw [pow_succ]; exact isLocallyPrincipalNonZeroDivisor_mul ih hI

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup
