import Desingularization.SemistableReduction.LevelSubgroups.RestrictedExpansionData
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActions
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n}

def trivialBigExtension (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩

lemma map_embedding_trivialBigExtension (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (f : MvPowerSeries (Fin (n - j)) P) :
    map ((trivialBigExtension hbig).i : P →+* (trivialBigExtension hbig).Q) f = f := by
  ext I
  rw [coeff_map]
  rfl

lemma countable_group (U : FrameSetting k p η j) (D : DeckGroupAction U) : (D.Γ : Set (U.AA ≃+* U.AA)).Countable := by
  have hsub : (D.Γ : Set (U.AA ≃+* U.AA)) ⊆
      ⋃ i : ℕ, {δ | δ ∈ D.Γ ∧ D.d δ ≤ 1 - 1 / ((i : ℝ) + 2)} := by
    intro δ hδ
    obtain ⟨h0, h1⟩ := D.d_lt δ hδ
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / (1 - D.d δ))
    refine Set.mem_iUnion.2 ⟨i, hδ, ?_⟩
    have hpos : 0 < 1 - D.d δ := by linarith
    have h2 : 1 / ((i : ℝ) + 2) ≤ 1 - D.d δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hi
      nlinarith
    linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun i => (D.fin _ ?_).countable)
  have : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
  linarith

noncomputable def settingOfFrame (Y : LevelData p η t j hj .top) (U : FrameSetting k p η j) (F : OrthonormalFlagFrame Y.T.toTangentSetting)
    (hUF : U.DerivedFrom Y.T.toTangentSetting F) (hKj : Y.Kj = Y.T.K') (D : DeckGroupAction U) (hcls : DeckGroupAction.ResidueClassesAreDecks U Y.Hj D) :
    RestrictedExpansionData k P η Y.S.M (n - j) where
  ex := Y.Hj.ex
  restr := Y.Hj.restr
  const := Y.Hj.const
  cls := Y.Hj.cls
  coord := Y.Hj.coord
  trans := fun z hz => by
    obtain ⟨g, hg, hgη, hgB⟩ := Y.Hj.trans (trivialBigExtension U.big) z hz
    refine ⟨g, hg, fun h => ?_, fun r c h => ?_⟩
    · have := hgη h; rw [map_embedding_trivialBigExtension] at this; exact this
    · have := hgB r c h; simp only [map_embedding_trivialBigExtension] at this; exact this
  K' := U.K'
  hval := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
    exact ⟨x, U.le₁ hx, hxr⟩
  sph := U.sph
  norm_le_supNorm_of_isOrthogonal := fun r h A hA hort y a => by
    have hA' : ∀ a l, A a l ∈ Y.Kj := fun a l => by rw [hKj, ← hUF.K']; exact hA a l
    have := Y.hull_cartesian r h (fun a l => ⟨A a l, hA' a l⟩) (fun y' a' => by
      have := hort (fun b => (y' b : P)) (fun b => by rw [hUF.K', ← hKj]; exact (y' b).2) a'
      exact this) y a
    exact this
  AA := U.AA
  K'_AA := fun x hx => U.aff.2.2.1 hx
  hL := U.hL
  Γ := D.Γ
  iso := D.iso
  apply_image_eq := D.apply_embedding_eq
  base := fun δ hδ y hy => (D.base δ hδ y hy).1
  cnt := countable_group U D
  cls1 := hcls.1
  cls2 := hcls.2.1
  cls3 := hcls.2.2
  N := U.N
  K'_N := fun x hx => U.le₂ (U.aff.2.2.1 hx)
  ηN := fun g => U.le₂ (U.hL g)
  small := U.small
  ac := U.big.ac
  sphP := U.big.sph
  onto := U.big.onto

variable (Y : LevelData p η t j hj .top) (U : FrameSetting k p η j) (F : OrthonormalFlagFrame Y.T.toTangentSetting)
  (hUF : U.DerivedFrom Y.T.toTangentSetting F) (hKj : Y.Kj = Y.T.K') (D : DeckGroupAction U) (hcls : DeckGroupAction.ResidueClassesAreDecks U Y.Hj D)

lemma settingOfFrame_actionRing : (settingOfFrame Y U F hUF hKj D hcls).AA = U.AA := rfl
lemma settingOfFrame_automorphismGroup : (settingOfFrame Y U F hUF hKj D hcls).Γ = D.Γ := rfl
lemma settingOfFrame_expansion : (settingOfFrame Y U F hUF hKj D hcls).ex = Y.Hj.ex := rfl
lemma settingOfFrame_baseField : (settingOfFrame Y U F hUF hKj D hcls).K' = U.K' := rfl

end

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
