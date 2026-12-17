import Desingularization.LogResolution.AdditivePolynomials.DeckTransport
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

def ExistsDeckAtOrigin (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop :=
  ∀ z : Fin j → P, SameBlock S hj 0 z → ∃ δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀ ∧
    (∀ m, constantCoeff (δ₀ m) = z m ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) ≤ ‖z‖) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (baseMap S hj m) = baseMap S hj m) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ₀ m)

def PolydiscPointsGeneric (S : TangentModelData p ι t j) : Prop :=
  ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

theorem exists_isDeckTransformation_of_sameBlock (hHom : IsometriesTransitiveOnBlocks S hj) (hG : PolydiscPointsGeneric S) (hE : ExistsDeckAtOrigin S hj) {a a' : Fin j → P}
    (hsb : SameBlock S hj a a') : ∃ δ, IsDeckTransformation S hj δ ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := hsb.1.1
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → P, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]; split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom g at' hg hat1 hgh
  have hTr : ∀ x, transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := fun x => rfl
  have hT0 : transport g τ 0 = a := by
    funext m
    rw [hTr]; simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : Fin j => (0 : P)) = 0 from rfl, evalTsum_zero_eq_constantCoeff, hτ0, hat, dif_pos (by simp)]; rfl
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hσT : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i)) = fun i => g (x i) := by
    intro x hx; funext i
    rw [hTr, ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hσ.1 i).1.hasBoundedCoeffs, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set pre : (Fin j → P) → Fin j → P := fun y i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)) with hpre
  have hpreD : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (pre y) := fun y hy i => by
    have h1 := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hσ hy i
    rw [hpre]; simp only
    have : ‖g (g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)))‖ = ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))‖ := hg _
    rw [g.apply_symm_apply] at this; rw [← this]; exact h1
  have hTpre : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → transport g τ (pre y) = y := by
    intro y hy; funext m
    rw [hTr]; simp only [hpre, g.apply_symm_apply]
    rw [← evalTsum_comp hσ hy (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set z := pre a' with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hpreD a' ha'
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hsz : SameBlock S hj 0 z := by
    rw [sameBlock_transport_iff hg hτ hτβ hbl h0D hzD, hT0, hz, hTpre a' ha']; exact hsb
  obtain ⟨δ₀, hδ₀, hδ₀c, hδ₀β, hδ₀s⟩ := hE z hsz
  set gd : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => map (g : P →+* P) (δ₀ i) with hgd
  have hgdA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism gd := isPolydiscAutomorphism_map (g : P →+* P) hg hδ₀
  set δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp gd (τ m)) with hδ
  have hδA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ := isPolydiscAutomorphism_comp hσ (isPolydiscAutomorphism_comp hgdA hτ)
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (δ m)) = transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ₀ m) := by
    intro x hx; funext m
    rw [hδ]; simp only
    rw [evalTsum_comp hσ (inOpenUnitPolydisc_transport hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), hσT x hx,
      evalTsum_comp hgdA (inOpenUnitPolydisc_comp hg hx) (hτ.1 m).1.hasBoundedCoeffs, hTr]
    congr 1; funext i
    rw [hgd]; exact evalTsum_map_of_hasBoundedCoeffs hg hx (hδ₀.1 i).1.hasBoundedCoeffs
  have hδβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m := by
    intro m
    rw [hδ, ← comp_comp_of_hasBoundedCoeffs hσ (isPolydiscAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_baseMap m), ← comp_comp_of_hasBoundedCoeffs hgdA hτ (hasBoundedCoeffs_baseMap m), hτβ,
      hgd, comp_map (g : P →+* P) hg hδ₀ (hasBoundedCoeffs_baseMap m), hδ₀β, ← hτβ, comp_comp_of_hasBoundedCoeffs hσ hτ (hasBoundedCoeffs_baseMap m),
      funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hδs : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → SameBlock S hj y fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) := by
    intro y hy
    have hx := hpreD y hy
    have e := key (pre y) hx
    rw [hTpre y hy] at e
    have := (sameBlock_transport_iff hg hτ hτβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ₀ hx)).1 (hδ₀s _ hx)
    rw [hTpre y hy] at this
    rw [e]; exact this
  refine ⟨δ, isDeckTransformation_of_sameBlock honto hδA hδβ hδs, ?_⟩
  have e := key 0 h0D
  rw [hT0] at e
  rw [e]
  have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ₀ m)) = z := funext fun m => by rw [evalTsum_zero_eq_constantCoeff, (hδ₀c m).1]
  rw [this, hz, hTpre a' ha']

theorem existsUnique_isDeckTransformation_of_sameBlock (hHom : IsometriesTransitiveOnBlocks S hj) (hG : PolydiscPointsGeneric S) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {a a' : Fin j → P} (hsb : SameBlock S hj a a') :
    ∃! δ, IsDeckTransformation S hj δ ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  obtain ⟨δ, hδ, he⟩ := exists_isDeckTransformation_of_sameBlock honto hHom hG hE hsb
  refine ⟨δ, ⟨hδ, he⟩, fun δ' ⟨hδ', he'⟩ => ?_⟩
  refine eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ hδ'.1 hδ.1 (fun m => by rw [hδ'.2.1, hδ.2.1]) hsb.1.1
    (fun m => ?_)
  have := congr_fun (he'.symm.trans he) m
  exact this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
