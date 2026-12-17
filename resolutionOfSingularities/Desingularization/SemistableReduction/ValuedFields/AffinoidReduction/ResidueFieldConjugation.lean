import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

theorem isConj_of_norm_lt_one (hU : HullDynamics.universalExtension.{u}) (E : FieldExtensionData k P) (ι : K →ₐ[k] P) (η : K →ₐ[k] E.Q)
    (hiso : ∀ h, ‖η h‖ = ‖ι h‖) (KK : Set E.Q) (hKK : ∀ h, η h ∈ KK) (hs : IsSmall KK) :
    ∃ g : E.Q ≃ₐ[k] E.Q, HullDynamics.iso g ∧ ∀ h : K, g (E.i (ι h)) = η h := by
  set f : K →ₐ[k] E.Q := E.i.comp ι with hf
  let e := AlgEquiv.ofInjectiveField f
  let M : Subfield E.Q := f.fieldRange.toSubfield
  let σ : M →+* E.Q := (η.comp e.symm.toAlgHom).toRingHom
  have hσ : ∀ h : K, σ ⟨f h, ⟨h, rfl⟩⟩ = η h := by
    intro h
    show η (e.symm ⟨f h, _⟩) = η h
    congr 1
    apply e.injective
    simp only [AlgEquiv.apply_symm_apply]
    rfl
  have hsiso : ∀ x : M, ‖σ x‖ = ‖(x : E.Q)‖ := by
    intro x
    obtain ⟨h, hh⟩ := x.2
    have hx : x = ⟨f h, ⟨h, rfl⟩⟩ := Subtype.ext hh.symm
    rw [hx, hσ h, hiso h]
    simp [hf, E.iso]
  have hMaxi : HullDynamics.IsMaximallyComplete E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hcard : #M < #(residue E.Q) := by
    have h1 : #M = #K := Cardinal.mk_congr e.toEquiv.symm
    have h2 : #K = #(Set.range η) := (Cardinal.mk_range_eq η η.injective).symm
    have h3 : #(Set.range η) ≤ #KK :=
      Cardinal.mk_le_mk_of_subset (by rintro _ ⟨h, rfl⟩; exact hKK h)
    exact lt_of_le_of_lt (h1 ▸ h2 ▸ h3) hs.1
  obtain ⟨g, hgi, hg⟩ := hU E.Q hMaxi M σ hsiso (Or.inl ⟨hs.2, hcard⟩)
  have hk : ∀ c : k, g (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have hm : algebraMap k E.Q c = f (algebraMap k K c) := by simp [hf]
    have := hg ⟨f (algebraMap k K c), ⟨_, rfl⟩⟩
    rw [hm]; rw [this, hσ]; simp
  refine ⟨AlgEquiv.ofRingEquiv (f := g) hk, hgi, fun h => ?_⟩
  have := hg ⟨f h, ⟨h, rfl⟩⟩
  rw [hσ] at this
  exact this

section
variable {P : Type u} [NormedField P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n} {w : Fin j → series j P} {E : FieldExtensionData k P}

theorem iSup_norm_of_zeroConstantCoeff (S : ChartPredatum p ι t j) (h : S.M) : IsBounded (S.Φ h) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (S.Φ h) = ‖ι h‖ := by
  have hb : IsBounded (S.Φ h) := ⟨‖ι h‖, fun I => S.vc.contr h I⟩
  refine ⟨hb, le_antisymm (SeriesComposition.supNorm_le (norm_nonneg _) (S.vc.contr h)) ?_⟩
  have := SeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_zero_eq_constantCoeff_apply, S.vc.const] at this
  exact this

theorem fieldEquiv_of_maximalIdeal (L : FieldTower S hj w E) (h : S.M) : ‖L.η h‖ = ‖ι h‖ := by
  obtain ⟨hb, hs⟩ := iSup_norm_of_zeroConstantCoeff S h
  let f : L.O := ⟨S.Φ h, (L.O_eq _).2 hb⟩
  rw [← L.ξ_L h f rfl, L.ξ_iso f]
  exact hs

theorem nonempty_fieldEquiv (hp : p ≠ 0) (L : FieldTower S hj w E) (h : K) : ‖L.η h‖ = ‖ι h‖ := by
  have h1 := fieldEquiv_of_maximalIdeal L ⟨h ^ p ^ S.a, S.pow_mem h⟩
  simp only [map_pow, norm_pow] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero _ hp)).1 h1

theorem residueFields_conj (hU : HullDynamics.universalExtension.{u}) (hp : p ≠ 0) (L : FieldTower S hj w E) :
    ∃ g : E.Q ≃ₐ[k] E.Q, HullDynamics.iso g ∧ ∀ h : K, g (E.i (ι h)) = L.η h :=
  isConj_of_norm_lt_one hU E ι L.η (nonempty_fieldEquiv hp L) L.KK
    (fun h => by rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩)
    L.small
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
