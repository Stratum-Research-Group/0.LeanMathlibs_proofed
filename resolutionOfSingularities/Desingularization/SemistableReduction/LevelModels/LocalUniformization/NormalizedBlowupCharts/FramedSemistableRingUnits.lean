import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussExtensionFactor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K' Kc : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]

theorem exists_castAdd_or_natAdd {m n : ℕ} (i : Fin (m + n)) : (∃ j, i = Fin.castAdd n j) ∨ ∃ j, i = Fin.natAdd m j := by
  by_cases h : i.val < m
  · left
    exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · right
    exact ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem prod_fin_cast {M : Type*} [CommMonoid M] {m n : ℕ} (h : m = n) (f : Fin n → M) :
    ∏ i : Fin m, f (Fin.cast h i) = ∏ i, f i := by
  subst h
  simp

theorem exists_framedSemistableRing_adjoin_units (hRS : SemistableChartLogCoordinates vk) {ζ : SeminormPoint vk Kc} {η₁ : SeminormPoint vk K'} (C : FramedSemistableRing ζ) (κ : Kc →ₐ[k] K') {s : ℕ}
    (w : Fin s → K') (hV : IsPurelyTranscendentalBy κ w) (hR : IsRestriction κ η₁ ζ) (hu : ∀ a, IsUnitIn η₁.R (w a) ∧ η₁.v (w a) < 1) :
    ∃ (C' : FramedSemistableRing η₁) (em : C.CoordIndex ↪ C'.CoordIndex) (nv : Fin s → C'.CoordIndex),
      IsLocalizationOf (Algebra.adjoin vk.integer (κ '' (C.R : Set Kc) ∪ Set.range w)) C'.R ∧
      (∀ a, C'.coord (em a) = κ (C.coord a) ∧ C'.isMultiplicative (em a) = C.isMultiplicative a) ∧
      (∀ b, C'.coord (nv b) = w b ∧ C'.isMultiplicative (nv b) = true) ∧ Function.Injective nv ∧ (∀ a b, em a ≠ nv b) ∧
      (∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b) ∧
      ((∀ i, ∃ j, C'.x i = κ (C.x j)) ∧ ∀ i, (∃ j, C'.x' i = κ (C.x' j)) ∨ ∃ b, C'.x' i = w b) ∧
      (∏ i, C'.x i) * ∏ j, C'.x' j = κ ((∏ i, C.x i) * ∏ j, C.x' j) * ∏ b, w b ∧
      ∀ (a : Fin C.r → ℤ) (b : Fin C.s → ℤ) (e : Fin s → ℤ), ∃ (a' : Fin C'.r → ℤ) (b' : Fin C'.s → ℤ),
        (∏ i, C'.x i ^ a' i) * ∏ j, C'.x' j ^ b' j =
          κ ((∏ j, C.x j ^ a j) * ∏ j, C.x' j ^ b j) * ∏ b, w b ^ e b := by
  obtain ⟨C', hr, hs, hc, hd, hloc, hx, hx', hy, hW⟩ := hRS.adj C κ w hV hR hu
  let emf : C.CoordIndex → C'.CoordIndex := fun a => match a with
    | Sum.inl i => Sum.inl (Fin.cast hr.symm i)
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (Fin.cast hc.symm i))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl (Fin.cast hd.symm i)))
    | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.castAdd s i))))
  have hinj : Function.Injective emf := by
    rintro (a | a | a | a) (b | b | b | b) h <;> simp [emf] at h ⊢ <;> first | exact h | (ext; exact h) | omega
  let nv : Fin s → C'.CoordIndex := fun b => Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd C.s b))))
  refine ⟨C', ⟨emf, hinj⟩, nv, hloc, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (a | a | a | a)
    · refine ⟨?_, rfl⟩
      show C'.x _ = κ (C.x a)
      rw [hx]; simp
    · refine ⟨?_, rfl⟩
      show C'.y _ = κ (C.y a)
      rw [hy]; simp
    · refine ⟨?_, rfl⟩
      show C'.W _ = κ (C.W a)
      rw [hW]; simp
    · refine ⟨?_, rfl⟩
      show C'.x' _ = κ (C.x' a)
      rw [hx']; simp
  · intro b
    refine ⟨?_, rfl⟩
    show C'.x' _ = w b
    rw [hx']; simp
  · intro a b h
    simp only [nv, Sum.inr.injEq, Fin.cast_inj] at h
    exact (Fin.natAdd_inj _).1 h
  · rintro (a | a | a | a) b h <;> simp [emf, nv] at h
    all_goals (have := congrArg Fin.val h; simp at this; omega)
  · rintro (i | i | i | i)
    · left; refine ⟨Sum.inl (Fin.cast hr i), ?_⟩
      show Sum.inl i = Sum.inl (Fin.cast hr.symm (Fin.cast hr i))
      simp
    · left; refine ⟨Sum.inr (Sum.inl (Fin.cast hc i)), ?_⟩
      show Sum.inr (Sum.inl i) = Sum.inr (Sum.inl (Fin.cast hc.symm (Fin.cast hc i)))
      simp
    · left; refine ⟨Sum.inr (Sum.inr (Sum.inl (Fin.cast hd i))), ?_⟩
      show Sum.inr (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr (Sum.inl (Fin.cast hd.symm (Fin.cast hd i))))
      simp
    · rcases exists_castAdd_or_natAdd (Fin.cast hs i) with ⟨j, hj⟩ | ⟨j, hj⟩
      · left; refine ⟨Sum.inr (Sum.inr (Sum.inr j)), ?_⟩
        show Sum.inr (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.castAdd s j))))
        rw [← hj]; simp
      · right; refine ⟨j, ?_⟩
        show Sum.inr (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd C.s j))))
        rw [← hj]; simp
  · intro i; exact ⟨Fin.cast hr i, hx i⟩
  · intro i
    rw [hx']
    rcases exists_castAdd_or_natAdd (Fin.cast hs i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · left; exact ⟨j, by rw [hj, Fin.append_left]⟩
    · right; exact ⟨j, by rw [hj, Fin.append_right]⟩
  · have h1 : ∏ i, C'.x i = κ (∏ i, C.x i) := by
      rw [map_prod, ← prod_fin_cast hr (fun i => κ (C.x i))]
      exact Finset.prod_congr rfl fun i _ => hx i
    have h2 : ∏ j, C'.x' j = κ (∏ j, C.x' j) * ∏ b, w b := by
      rw [map_prod, Finset.prod_congr rfl fun i _ => hx' i,
        prod_fin_cast hs (Fin.append (fun b => κ (C.x' b)) w), Fin.prod_univ_add]
      simp [Fin.append_left, Fin.append_right]
    rw [h1, h2, map_mul, mul_assoc]
  · intro a b e
    refine ⟨fun i => a (Fin.cast hr i), fun i => Fin.append b e (Fin.cast hs i), ?_⟩
    have h1 : ∏ i, C'.x i ^ a (Fin.cast hr i) = κ (∏ i, C.x i ^ a i) := by
      rw [map_prod, ← prod_fin_cast hr (fun i => κ (C.x i ^ a i))]
      exact Finset.prod_congr rfl fun i _ => by rw [hx, map_zpow₀]
    have h2 : ∏ j, C'.x' j ^ Fin.append b e (Fin.cast hs j) = κ (∏ j, C.x' j ^ b j) * ∏ b, w b ^ e b := by
      rw [map_prod, Finset.prod_congr rfl fun i _ => by rw [hx' i],
        prod_fin_cast hs (fun j => Fin.append (fun b => κ (C.x' b)) w j ^ Fin.append b e j), Fin.prod_univ_add]
      simp [Fin.append_left, Fin.append_right, map_zpow₀]
    rw [h1, h2, map_mul, mul_assoc]
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
