import Desingularization.SemistableReduction.InitialFrames.ModelCoords
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem exists_isometric_algEquiv_of_near (hSmallEmbExtendsToRingEquiv : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (E' : BigIsometricExtension k E.Q) (η' Q' : K →ₐ[k] E'.Q)
    (hn : Desingularization.NonarchimedeanAnalysis.DistLtOne (η' : K → E'.Q) Q') :
    ∃ g : E'.Q ≃ₐ[k] E'.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ y, ‖g y‖ = ‖y‖) ∧ ∀ h, g (η' h) = Q' h := by
  have : IsAlgClosed E'.Q := E'.big.ac
  obtain ⟨c, hc1, hc⟩ := hn
  let e := AlgEquiv.ofInjectiveField η'
  have he : ∀ h, e.symm ⟨η' h, ⟨h, rfl⟩⟩ = h := fun h => by
    apply e.injective; rw [AlgEquiv.apply_symm_apply]; rfl
  let Lf : Subfield E'.Q := η'.fieldRange.toSubfield
  let incl : Lf →+* η'.range :=
    { toFun := fun x => ⟨x.1, by obtain ⟨h, hh⟩ := x.2; exact ⟨h, hh⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let σ : Lf →+* E'.Q := ((Q' : K →+* E'.Q).comp (e.symm : η'.range →ₐ[k] K).toRingHom).comp incl
  have hσ : ∀ h, σ ⟨η' h, ⟨h, rfl⟩⟩ = Q' h := fun h => by
    show Q' (e.symm ⟨η' h, ⟨h, rfl⟩⟩) = _; rw [he]
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbExtendsToRingEquiv E'.Q E'.big.sph Lf σ (by
    rintro ⟨y, ⟨h, rfl⟩⟩ hy
    have hy' : η' h ≠ 0 := fun e0 => hy (Subtype.ext e0)
    have hpos : 0 < ‖η' h‖ := norm_pos_iff.2 hy'
    show ‖σ ⟨η' h, ⟨h, rfl⟩⟩ - η' h‖ < ‖η' h‖
    rw [hσ]
    calc ‖Q' h - η' h‖ ≤ c * ‖η' h‖ := hc h
      _ < ‖η' h‖ := by nlinarith)
  have hρk : ∀ a : k, ρ (algebraMap k E'.Q a) = algebraMap k E'.Q a := by
    intro a
    have e1 : algebraMap k E'.Q a = η' (algebraMap k K a) := (η'.commutes a).symm
    calc ρ (algebraMap k E'.Q a) = ρ (η' (algebraMap k K a)) := by rw [e1]
      _ = σ ⟨η' (algebraMap k K a), ⟨algebraMap k K a, rfl⟩⟩ :=
        hρ2 (⟨η' (algebraMap k K a), ⟨algebraMap k K a, rfl⟩⟩ : Lf)
      _ = Q' (algebraMap k K a) := hσ _
      _ = algebraMap k E'.Q a := Q'.commutes a
  let g : E'.Q ≃ₐ[k] E'.Q := AlgEquiv.ofRingEquiv (f := ρ) hρk
  have hgi : ∀ y, y ≠ 0 → ‖g y - y‖ < ‖y‖ := hρ1
  refine ⟨g, hgi, fun y => ?_, fun h => ?_⟩
  · by_cases hy : y = 0
    · subst hy; simp
    · have h1 := hgi y hy
      calc ‖g y‖ = ‖(g y - y) + y‖ := by rw [sub_add_cancel]
        _ = max ‖g y - y‖ ‖y‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
        _ = ‖y‖ := max_eq_right h1.le
  · show ρ (η' h) = Q' h
    rw [← hσ]; exact hρ2 ⟨η' h, ⟨h, rfl⟩⟩

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
