import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MonomialReindexing
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x) (z : Fin j → T.K')

def compositumUnit : K →+* T.KK := (η : K →+* P).codRestrict T.KK T.L_le

noncomputable def firstLocalField : Subfield G.E := ((thetaSeries T G).comp (compositumUnit T)).fieldRange

lemma mem_unitLattice (x : G.E) : x ∈ firstLocalField T G ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (hasBoundedCoeffs_series T h)⟩ := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, translation_linear T G h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, translation_linear T G h⟩

lemma generator_mem (l : Fin Δ.Fr.m) : firstHeight T F Δ G l ∈ firstLocalField T G := ⟨F.h (Fin.cast Δ.em l), rfl⟩

noncomputable def completedPolynomial : Subfield G.E := (firstPolynomial T G G').map (firstExtensionField T G G').subtype

lemma mem_polydisc (x : G.E) : x ∈ completedPolynomial T G G' ↔ ∃ c, x = G.ψ (algebraMap P G.O c) := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, const_coe T G G' c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨constantCoeff T G G' c, const_mem T G G' c, const_coe T G G' c⟩

include hte htc in
lemma bound_le_one (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (θ₀ : T.K')
    (hB : Δ.Fr.B ≤ initialCompletion T z ⊔ Subfield.closure {θ₀}) :
    Δ.Fr.B.map (reducedThetaSeries T G G' tay' htl) ≤
      firstCompletion T G G' tay' htl z ⊔ Subfield.closure {reducedThetaSeries T G G' tay' htl θ₀} := by
  rw [Subfield.map_le_iff_le_comap]
  refine hB.trans (sup_le (fun x hx => ?_) (Subfield.closure_le.mpr ?_))
  · exact (le_sup_left : firstCompletion T G G' tay' htl z ≤ _) (closure_subfield_le T G G' tay' htl hte htc z hz1 x hx)
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change reducedThetaSeries T G G' tay' htl θ₀ ∈ firstCompletion T G G' tay' htl z ⊔ Subfield.closure {reducedThetaSeries T G G' tay' htl θ₀}
    exact (le_sup_right : Subfield.closure {reducedThetaSeries T G G' tay' htl θ₀} ≤
      firstCompletion T G G' tay' htl z ⊔ Subfield.closure {reducedThetaSeries T G G' tay' htl θ₀}) (Subfield.subset_closure rfl)

include hte htc in
theorem isAlgebraic_base (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) {i : ℕ} (τ : Fin i → P) (hτ : ∀ l, τ l ∈ T.KK)
    (halg : ∀ h : K, IsAlgebraic ((initialCompletion T z).map T.K'.subtype ⊔ Subfield.closure (Set.range τ) :
      Subfield P) (η h)) (y : G.E) (hy : y ∈ firstLocalField T G) :
    IsAlgebraic ((firstCompletion T G G' tay' htl z).map (firstExtensionField T G G').subtype ⊔
      Subfield.closure (Set.range fun l => thetaSeries T G ⟨τ l, hτ l⟩) : Subfield G.E) y := by
  obtain ⟨h, rfl⟩ := hy
  set A₀ : Subfield P := (initialCompletion T z).map T.K'.subtype ⊔ Subfield.closure (Set.range τ)
  set A₁ : Subfield G.E := (firstCompletion T G G' tay' htl z).map (firstExtensionField T G G').subtype ⊔
      Subfield.closure (Set.range fun l => thetaSeries T G ⟨τ l, hτ l⟩)
  have hA : A₀ ≤ T.KK := sup_le (by rintro _ ⟨x, _, rfl⟩; exact T.le₂ x.2)
    (Subfield.closure_le.mpr (by rintro _ ⟨l, rfl⟩; exact hτ l))
  have hS : A₀ ≤ (A₁.comap (thetaSeries T G)).map T.KK.subtype := by
    refine sup_le ?_ (Subfield.closure_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨inclusion T x, ?_, rfl⟩
      change thetaSeries T G (inclusion T x) ∈ A₁
      rw [show thetaSeries T G (inclusion T x) = ((reducedThetaSeries T G G' tay' htl x : firstExtensionField T G G') : G.E) from
        (restrictedTranslation_coe T G G' tay' htl hte x).symm]
      exact (le_sup_left : _ ≤ A₁) ⟨_, closure_subfield_le T G G' tay' htl hte htc z hz1 x hx, rfl⟩
    · rintro _ ⟨l, rfl⟩
      refine ⟨⟨τ l, hτ l⟩, ?_, rfl⟩
      exact (le_sup_right : _ ≤ A₁) (Subfield.subset_closure ⟨l, rfl⟩)
  have hAB : ∀ a (ha : a ∈ A₀), thetaSeries T G ⟨a, hA ha⟩ ∈ A₁ := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := hS ha
    have hb' : b = ⟨a, hA ha⟩ := Subtype.ext hba
    rw [← hb']
    exact hb
  exact isAlgebraic_transfer T.KK (thetaSeries T G) A₀ hA A₁ hAB (η h) (T.L_le h) (halg h)
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
