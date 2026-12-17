import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']

lemma card_residueClasses_le (f : Q →+* Q') (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (residue Q) ≤ Cardinal.mk (residue Q') := by
  let g : stalk Q →+* stalk Q' :=
    (f.comp (stalk Q).subtype).codRestrict (stalk Q') fun x => by
      rw [RingHom.comp_apply, mem_integers, hf]; exact mem_integers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [isUnit_integers_iff] at ha ⊢
    have : ((g a : stalk Q') : Q') = f a := rfl
    rwa [this, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective

variable (j : Q →+* Q')

noncomputable def baseChangeEquiv (S : Subfield Q) : S ≃+* S.map j :=
  RingEquiv.ofBijective
    ((j.comp S.subtype).codRestrict (S.map j) fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    ⟨fun x y h => Subtype.ext (j.injective (congrArg Subtype.val h)),
     fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp] lemma coordEquiv_apply (S : Subfield Q) (x : S) : ((baseChangeEquiv j S x : S.map j) : Q') = j x := rfl

lemma coordEquiv_symm (S : Subfield Q) (y : S.map j) : j ((baseChangeEquiv j S).symm y : Q) = y := by
  rw [← coordEquiv_apply, RingEquiv.apply_symm_apply]

lemma mem_image_of (S : Subfield Q) {x : Q} (hx : x ∈ S) : j x ∈ S.map j := Subfield.mem_map.2 ⟨x, hx, rfl⟩

lemma isBounded_restrictedMap {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) {f : PowerSeries S} (hf : IsBounded f) : IsBounded (PowerSeries.map e f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun I => by
    show ‖e (coeff I f)‖ ≤ B
    rw [he]; exact hB I⟩

lemma supNorm_restrictedMap {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) (f : PowerSeries S) : supNorm (PowerSeries.map e f) = supNorm f := by
  unfold supNorm; congr 1; funext I
  show ‖e (coeff I f)‖ = _
  rw [he]

lemma isOrthogonalBasis_map (p : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {E E' : Type u} [NormedField E]
    [NormedField E'] (e : E ≃+* E') (he : ∀ x, ‖e x‖ = ‖x‖) {u : σ → E} (hu : IsOrthogonalBasis p u) :
    IsOrthogonalBasis p (fun m => e (u m)) := by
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

lemma isClosed_image [CompleteSpace Q] (S : Subfield Q) (hS : IsClosed (S : Set Q)) :
    IsClosed ((S.map j : Subfield Q') : Set Q') := by
  have hiso : Isometry j := AddMonoidHomClass.isometry_of_norm j hj
  rw [Subfield.coe_map]
  exact ((hiso.isUniformInducing.isComplete_iff).2 hS.isComplete).isClosed

lemma norm_coordEquiv_symm (S : Subfield Q) (y : S.map j) : ‖(baseChangeEquiv j S).symm y‖ = ‖y‖ := by
  have : ‖baseChangeEquiv j S ((baseChangeEquiv j S).symm y)‖ = ‖(baseChangeEquiv j S).symm y‖ := hj _
  rw [RingEquiv.apply_symm_apply] at this; exact this.symm

noncomputable def pullback (S : Subfield Q) (f : {f : PowerSeries (S.map j) // IsBounded f}) :
    {f : PowerSeries S // IsBounded f} :=
  ⟨PowerSeries.map ((baseChangeEquiv j S).symm : S.map j →+* S) f.1,
    isBounded_restrictedMap _ (norm_coordEquiv_symm hj S) f.2⟩

noncomputable def pushforward (S : Subfield Q) (f : {f : PowerSeries S // IsBounded f}) :
    {f : PowerSeries (S.map j) // IsBounded f} :=
  ⟨PowerSeries.map ((baseChangeEquiv j S) : S →+* S.map j) f.1, isBounded_restrictedMap _ (fun x => hj x) f.2⟩

lemma pullback_pushforward (S : Subfield Q) (f : {f : PowerSeries S // IsBounded f}) :
    pullback hj S (pushforward hj S f) = f := by
  apply Subtype.ext
  ext n
  simp [pullback, pushforward, PowerSeries.coeff_map]

noncomputable def seriesFieldMap [CompleteSpace Q] {N₀ N : Subfield Q} (Z : SeriesFieldData N₀ N) :
    SeriesFieldData (N₀.map j) (N.map j) where
  ζ f := j (Z.ζ (pullback hj N₀ f))
  mem f := mem_image_of j N (Z.mem _)
  add f g h e := by
    rw [← map_add, ← Z.add (pullback hj N₀ f) (pullback hj N₀ g) (pullback hj N₀ h)
      (by simp only [pullback, e, map_add])]
  mul f g h e := by
    rw [← map_mul, ← Z.mul (pullback hj N₀ f) (pullback hj N₀ g) (pullback hj N₀ h)
      (by simp only [pullback, e, map_mul])]
  iso f := by rw [hj, Z.iso]; exact supNorm_restrictedMap _ (norm_coordEquiv_symm hj N₀) _
  cst c f e := by
    rw [Z.cst ((baseChangeEquiv j N₀).symm c) (pullback hj N₀ f) (by simp only [pullback, e, PowerSeries.map_C]; rfl),
      coordEquiv_symm]
  dense x hx ε hε := by
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨f, g, hfg⟩ := Z.dense y hy ε hε
    refine ⟨pushforward hj N₀ f, pushforward hj N₀ g, ?_⟩
    rw [pullback_pushforward, pullback_pushforward, ← map_div₀, ← map_sub, hj]; exact hfg
  closed := isClosed_image hj N Z.closed

lemma seriesMap_rootOfUnity [CompleteSpace Q] {N₀ N : Subfield Q} (Z : SeriesFieldData N₀ N) (f) :
    (seriesFieldMap hj Z).ζ f = j (Z.ζ (pullback hj N₀ f)) := rfl
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
