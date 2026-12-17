import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GaussExtensionComp
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' Kc : Type u} [Field k] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]

theorem exists_eq_castAdd_or_exists_eq_natAdd {m n : ℕ} (i : Fin (m + n)) : (∃ j, i = Fin.castAdd n j) ∨ ∃ j, i = Fin.natAdd m j := by
  by_cases h : i.val < m
  · left; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · right; exact ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem exists_logRegularLocalRing_adjoin (hRS : RegularChartLogCoord k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (C : LogRegularLocalRing ζ) (κ : Kc →ₐ[k] K') {s : ℕ}
    (w : Fin s → K') (hV : IsPureTranscendentalBy κ w) (hR : IsRestriction κ η₁ ζ) (hu : ∀ a, IsUnitIn η₁.R (w a) ∧ η₁.v (w a) < 1) :
    ∃ (C' : LogRegularLocalRing η₁) (em : C.CoordinateIndex ↪ C'.CoordinateIndex) (nv : Fin s → C'.CoordinateIndex),
      IsLocalizationOf (Algebra.adjoin k (κ '' (C.R : Set Kc) ∪ Set.range w)) C'.R ∧
      (∀ a, C'.coord (em a) = κ (C.coord a) ∧ C'.isLogCoord (em a) = C.isLogCoord a) ∧
      (∀ b, C'.coord (nv b) = w b ∧ C'.isLogCoord (nv b) = true) ∧ Function.Injective nv ∧ (∀ a b, em a ≠ nv b) ∧
      (∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b) ∧ (∀ i, (∃ j, C'.x i = κ (C.x j)) ∨ ∃ b, C'.x i = w b) ∧
      ∏ i, C'.x i = κ (∏ i, C.x i) * ∏ b, w b ∧
      ∀ (a : Fin C.r → ℤ) (e : Fin s → ℤ), ∃ a' : Fin C'.r → ℤ,
        ∏ i, C'.x i ^ a' i = κ (∏ j, C.x j ^ a j) * ∏ b, w b ^ e b := by
  obtain ⟨C', hr, hc, hd, hloc, hx, hy, hW⟩ := hRS.adj C κ w hV hR hu
  let emf : C.CoordinateIndex → C'.CoordinateIndex := fun a => match a with
    | Sum.inl i => Sum.inl (Fin.cast hr.symm (Fin.castAdd s i))
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (Fin.cast hc.symm i))
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Fin.cast hd.symm i))
  have hinj : Function.Injective emf := by
    rintro (a | a | a) (b | b | b) h <;> simp [emf] at h ⊢ <;> first | exact h | (ext; exact h) | omega
  let nv : Fin s → C'.CoordinateIndex := fun b => Sum.inl (Fin.cast hr.symm (Fin.natAdd C.r b))
  refine ⟨C', ⟨emf, hinj⟩, nv, hloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | a | a)
    · refine ⟨?_, rfl⟩
      show C'.x _ = κ (C.x a)
      rw [hx]; simp
    · refine ⟨?_, rfl⟩
      show C'.y _ = κ (C.y a)
      rw [hy]; simp
    · refine ⟨?_, rfl⟩
      show C'.W _ = κ (C.W a)
      rw [hW]; simp
  · intro b
    refine ⟨?_, rfl⟩
    show C'.x _ = w b
    rw [hx]; simp
  · intro a b h
    simp only [nv, Sum.inl.injEq, Fin.cast_inj] at h
    exact (Fin.natAdd_inj _).1 h
  · rintro (a | a | a) b h <;> simp [emf, nv] at h
    have := congrArg Fin.val h; simp at this; omega
  · rintro (i | i | i)
    · rcases exists_eq_castAdd_or_exists_eq_natAdd (Fin.cast hr i) with ⟨j, hj⟩ | ⟨j, hj⟩
      · left; refine ⟨Sum.inl j, ?_⟩
        show Sum.inl i = Sum.inl (Fin.cast hr.symm (Fin.castAdd s j))
        rw [← hj]; simp
      · right; refine ⟨j, ?_⟩
        show Sum.inl i = Sum.inl (Fin.cast hr.symm (Fin.natAdd C.r j))
        rw [← hj]; simp
    · left; refine ⟨Sum.inr (Sum.inl (Fin.cast hc i)), ?_⟩
      show Sum.inr (Sum.inl i) = Sum.inr (Sum.inl (Fin.cast hc.symm (Fin.cast hc i)))
      simp
    · left; refine ⟨Sum.inr (Sum.inr (Fin.cast hd i)), ?_⟩
      show Sum.inr (Sum.inr i) = Sum.inr (Sum.inr (Fin.cast hd.symm (Fin.cast hd i)))
      simp
  · intro i
    rw [hx]
    rcases exists_eq_castAdd_or_exists_eq_natAdd (Fin.cast hr i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · left; exact ⟨j, by rw [hj, Fin.append_left]⟩
    · right; exact ⟨j, by rw [hj, Fin.append_right]⟩
  · simp_rw [hx]
    rw [← (finCongr hr).symm.prod_comp, map_prod]
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · intro a e
    refine ⟨fun i => Fin.append a e (Fin.cast hr i), ?_⟩
    simp_rw [hx]
    rw [← (finCongr hr).symm.prod_comp, map_prod]
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right, map_zpow₀]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
