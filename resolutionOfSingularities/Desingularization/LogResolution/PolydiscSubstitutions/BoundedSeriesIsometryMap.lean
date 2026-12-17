import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']

lemma mk_normResidueField_le_of_isometry (f : Q →+* Q') (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q') := by
  let g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q' :=
    (f.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') fun x => by
      rw [RingHom.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers, hf]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff] at ha ⊢
    have : ((g a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') : Q') = f a := rfl
    rwa [this, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective

variable (j : Q →+* Q')

noncomputable def subfieldEquivMap (S : Subfield Q) : S ≃+* S.map j :=
  RingEquiv.ofBijective
    ((j.comp S.subtype).codRestrict (S.map j) fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    ⟨fun x y h => Subtype.ext (j.injective (congrArg Subtype.val h)),
     fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp] lemma coe_subfieldEquivMap (S : Subfield Q) (x : S) : ((subfieldEquivMap j S x : S.map j) : Q') = j x := rfl

lemma apply_subfieldEquivMap_symm (S : Subfield Q) (y : S.map j) : j ((subfieldEquivMap j S).symm y : Q) = y := by
  rw [← coe_subfieldEquivMap, RingEquiv.apply_symm_apply]

lemma apply_mem_map (S : Subfield Q) {x : Q} (hx : x ∈ S) : j x ∈ S.map j :=
  Subfield.mem_map.2 ⟨x, hx, rfl⟩

lemma hasBoundedCoeffs_map_of_isometry {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) {f : PowerSeries S} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.map e f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun I => by
    show ‖e (coeff I f)‖ ≤ B
    rw [he]; exact hB I⟩

lemma supNorm_map_of_isometry {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) (f : PowerSeries S) : Desingularization.NonarchimedeanAnalysis.supNorm (PowerSeries.map e f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I
  show ‖e (coeff I f)‖ = _
  rw [he]

lemma isOrthonormalPBasis_map_of_isometry (p : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {E E' : Type u} [NormedField E]
    [NormedField E'] (e : E ≃+* E') (he : ∀ x, ‖e x‖ = ‖x‖) {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => e (u m)) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    rw [← e.apply_symm_apply x, ha, map_sum]
    simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have hs : e (∑ I, (∏ m, u m ^ (I m : ℕ)) * (e.symm (a I)) ^ p) =
        ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [← hs, he]
    have : ‖e.symm (a J)‖ = ‖a J‖ := by rw [← he, RingEquiv.apply_symm_apply]
    rw [← this]; exact h.1

variable {j} (hj : ∀ x, ‖j x‖ = ‖x‖)
include hj

lemma isClosed_subfieldMap_of_isClosed [CompleteSpace Q] (S : Subfield Q) (hS : IsClosed (S : Set Q)) :
    IsClosed ((S.map j : Subfield Q') : Set Q') := by
  have hiso : Isometry j := AddMonoidHomClass.isometry_of_norm j hj
  rw [Subfield.coe_map]
  exact ((hiso.isUniformInducing.isComplete_iff).2 hS.isComplete).isClosed

lemma norm_subfieldEquivMap_symm (S : Subfield Q) (y : S.map j) : ‖(subfieldEquivMap j S).symm y‖ = ‖y‖ := by
  have : ‖subfieldEquivMap j S ((subfieldEquivMap j S).symm y)‖ = ‖(subfieldEquivMap j S).symm y‖ := hj _
  rw [RingEquiv.apply_symm_apply] at this; exact this.symm

noncomputable def pullBoundedSeries (S : Subfield Q) (f : {f : PowerSeries (S.map j) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.map ((subfieldEquivMap j S).symm : S.map j →+* S) f.1,
    hasBoundedCoeffs_map_of_isometry _ (norm_subfieldEquivMap_symm hj S) f.2⟩

noncomputable def pushBoundedSeries (S : Subfield Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    {f : PowerSeries (S.map j) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.map ((subfieldEquivMap j S) : S →+* S.map j) f.1, hasBoundedCoeffs_map_of_isometry _ (fun x => hj x) f.2⟩

lemma pullBoundedSeries_pushBoundedSeries (S : Subfield Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    pullBoundedSeries hj S (pushBoundedSeries hj S f) = f := by
  apply Subtype.ext
  ext n
  simp [pullBoundedSeries, pushBoundedSeries, PowerSeries.coeff_map]

noncomputable def boundedSeriesFieldMap [CompleteSpace Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N) :
    BoundedSeriesField (N₀.map j) (N.map j) where
  ζ f := j (Z.ζ (pullBoundedSeries hj N₀ f))
  mem f := apply_mem_map j N (Z.mem _)
  add f g h e := by
    rw [← map_add, ← Z.add (pullBoundedSeries hj N₀ f) (pullBoundedSeries hj N₀ g) (pullBoundedSeries hj N₀ h)
      (by simp only [pullBoundedSeries, e, map_add])]
  mul f g h e := by
    rw [← map_mul, ← Z.mul (pullBoundedSeries hj N₀ f) (pullBoundedSeries hj N₀ g) (pullBoundedSeries hj N₀ h)
      (by simp only [pullBoundedSeries, e, map_mul])]
  iso f := by rw [hj, Z.iso]; exact supNorm_map_of_isometry _ (norm_subfieldEquivMap_symm hj N₀) _
  cst c f e := by
    rw [Z.cst ((subfieldEquivMap j N₀).symm c) (pullBoundedSeries hj N₀ f) (by simp only [pullBoundedSeries, e, PowerSeries.map_C]; rfl),
      apply_subfieldEquivMap_symm]
  dense x hx ε hε := by
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨f, g, hfg⟩ := Z.dense y hy ε hε
    refine ⟨pushBoundedSeries hj N₀ f, pushBoundedSeries hj N₀ g, ?_⟩
    rw [pullBoundedSeries_pushBoundedSeries, pullBoundedSeries_pushBoundedSeries, ← map_div₀, ← map_sub, hj]; exact hfg
  closed := isClosed_subfieldMap_of_isClosed hj N Z.closed

lemma boundedSeriesFieldMap_eval [CompleteSpace Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N) (f) :
    (boundedSeriesFieldMap hj Z).ζ f = j (Z.ζ (pullBoundedSeries hj N₀ f)) := rfl
end
end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
