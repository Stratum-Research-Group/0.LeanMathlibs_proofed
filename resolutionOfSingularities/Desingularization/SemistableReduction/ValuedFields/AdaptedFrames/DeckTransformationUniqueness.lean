import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Translation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

def ExistsDeckTransformation (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop :=
  ∀ z : Fin j → P, IsInSameBlock S hj 0 z → ∃ δ₀ : Fin j → series j P, IsAutomorphism δ₀ ∧
    (∀ m, constantCoeff (δ₀ m) = z m ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m) ≤ ‖z‖) ∧
    (∀ m, comparison δ₀ (beta S hj m) = beta S hj m) ∧ ∀ x, IsInDomain x → IsInSameBlock S hj x fun m => evalAt x (δ₀ m)

def invariantPoints (S : ChartPredatum p ι t j) : Prop :=
  ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ ∀ h : S.M, g (ι h) = evalAt a (S.Φ h)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

theorem exists_deck (hHom : ballHom S hj) (hG : invariantPoints S) (hE : ExistsDeckTransformation S hj) {a a' : Fin j → P}
    (hsb : IsInSameBlock S hj a a') : ∃ δ, IsDeckTransformation S hj δ ∧ a' = fun m => evalAt a (δ m) := by
  have ha : IsInDomain a := hsb.1.1
  have ha' : IsInDomain a' := hsb.1.2.1
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → P, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]; split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := mem_group_of_iso hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom g at' hg hat1 hgh
  have hTr : ∀ x, trace g τ x = fun m => evalAt (fun i => g (x i)) (τ m) := fun x => rfl
  have hT0 : trace g τ 0 = a := by
    funext m
    rw [hTr]; simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : Fin j => (0 : P)) = 0 from rfl, eval_zero_point, hτ0, hat, dif_pos (by simp)]; rfl
  obtain ⟨σ, hσ, hτσ, hστ⟩ := SeriesComposition.isAutomorphism_inv hτ
  have hσT : ∀ x, IsInDomain x → (fun i => evalAt (trace g τ x) (σ i)) = fun i => g (x i) := by
    intro x hx; funext i
    rw [hTr, ← eval_comp hτ (mem_domain_deck hg hx) (hσ.1 i).1.isBounded, hτσ, SeriesComposition.eval_X]
  set pre : (Fin j → P) → Fin j → P := fun y i => g.symm (evalAt y (σ i)) with hpre
  have hpreD : ∀ y, IsInDomain y → IsInDomain (pre y) := fun y hy i => by
    have h1 := mem_domain_eval hσ hy i
    rw [hpre]; simp only
    have : ‖g (g.symm (evalAt y (σ i)))‖ = ‖g.symm (evalAt y (σ i))‖ := hg _
    rw [g.apply_symm_apply] at this; rw [← this]; exact h1
  have hTpre : ∀ y, IsInDomain y → trace g τ (pre y) = y := by
    intro y hy; funext m
    rw [hTr]; simp only [hpre, g.apply_symm_apply]
    rw [← eval_comp hσ hy (hτ.1 m).1.isBounded, hστ, SeriesComposition.eval_X]
  set z := pre a' with hz
  have hzD : IsInDomain z := hpreD a' ha'
  have h0D : IsInDomain (0 : Fin j → P) := fun m => by simp
  have hsz : IsInSameBlock S hj 0 z := by
    rw [sameFiber_translate hg hτ hτβ hbl h0D hzD, hT0, hz, hTpre a' ha']; exact hsb
  obtain ⟨δ₀, hδ₀, hδ₀c, hδ₀β, hδ₀s⟩ := hE z hsz
  set gd : Fin j → series j P := fun i => map (g : P →+* P) (δ₀ i) with hgd
  have hgdA : IsAutomorphism gd := isAutomorphism_map (g : P →+* P) hg hδ₀
  set δ : Fin j → series j P := fun m => comparison σ (comparison gd (τ m)) with hδ
  have hδA : IsAutomorphism δ := isAutomorphism_comp hσ (isAutomorphism_comp hgdA hτ)
  have key : ∀ x, IsInDomain x → (fun m => evalAt (trace g τ x) (δ m)) = trace g τ fun m => evalAt x (δ₀ m) := by
    intro x hx; funext m
    rw [hδ]; simp only
    rw [eval_comp hσ (mem_domain_translate hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.isBounded), hσT x hx,
      eval_comp hgdA (mem_domain_deck hg hx) (hτ.1 m).1.isBounded, hTr]
    congr 1; funext i
    rw [hgd]; exact deck_evalAt hg hx (hδ₀.1 i).1.isBounded
  have hδβ : ∀ m, comparison δ (beta S hj m) = beta S hj m := by
    intro m
    rw [hδ, ← comp_comp hσ (isAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_comparisonMap m), ← comp_comp hgdA hτ (hasBoundedCoeffs_comparisonMap m), hτβ,
      hgd, comp_map (g : P →+* P) hg hδ₀ (hasBoundedCoeffs_comparisonMap m), hδ₀β, ← hτβ, comp_comp hσ hτ (hasBoundedCoeffs_comparisonMap m),
      funext hστ, SeriesComposition.comp_X_eq_self]
  have hδs : ∀ y, IsInDomain y → IsInSameBlock S hj y fun m => evalAt y (δ m) := by
    intro y hy
    have hx := hpreD y hy
    have e := key (pre y) hx
    rw [hTpre y hy] at e
    have := (sameFiber_translate hg hτ hτβ hbl hx (mem_domain_eval hδ₀ hx)).1 (hδ₀s _ hx)
    rw [hTpre y hy] at this
    rw [e]; exact this
  refine ⟨δ, isDeckTransformation_of_isInSameBlock honto hδA hδβ hδs, ?_⟩
  have e := key 0 h0D
  rw [hT0] at e
  rw [e]
  have : (fun m => evalAt 0 (δ₀ m)) = z := funext fun m => by rw [eval_zero_point, (hδ₀c m).1]
  rw [this, hz, hTpre a' ha']

theorem existsUnique_deck (hHom : ballHom S hj) (hG : invariantPoints S) (hE : ExistsDeckTransformation S hj) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {a a' : Fin j → P} (hsb : IsInSameBlock S hj a a') :
    ∃! δ, IsDeckTransformation S hj δ ∧ a' = fun m => evalAt a (δ m) := by
  obtain ⟨δ, hδ, he⟩ := exists_deck honto hHom hG hE hsb
  refine ⟨δ, ⟨hδ, he⟩, fun δ' ⟨hδ', he'⟩ => ?_⟩
  refine automorphism_unique (fun m => hasBoundedCoeffs_comparisonMap m) hJ hδ'.1 hδ.1 (fun m => by rw [hδ'.2.1, hδ.2.1]) hsb.1.1
    (fun m => ?_)
  have := congr_fun (he'.symm.trans he) m
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
