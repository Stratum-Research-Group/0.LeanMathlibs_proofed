import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionData
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n}

def idExtension (hbig : LargeAction k P) : FieldExtensionData k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩

lemma map_extension (hbig : LargeAction k P) (f : MvPowerSeries (Fin (n - j)) P) :
    map ((idExtension hbig).i : P →+* (idExtension hbig).Q) f = f := by
  ext I
  rw [coeff_map]
  rfl

lemma countable (U : UnitData k p η j) (D : DeckAction U) : (D.Γ : Set (U.AA ≃+* U.AA)).Countable := by
  have hsub : (D.Γ : Set (U.AA ≃+* U.AA)) ⊆ ⋃ i : ℕ, {δ | δ ∈ D.Γ ∧ D.d δ ≤ 1 - 1 / ((i : ℝ) + 2)} := by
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

noncomputable def derivationOf (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j) (F : OrthogonalFrame Y.T.toReductionSetting)
    (hUF : U.EquivData Y.T.toReductionSetting F) (hKj : Y.Kj = Y.T.K') (D : DeckAction U) (hcls : DeckAction.ActionClass U Y.Hj D) :
    ExtensionData k P η Y.S.M (n - j) where
  ex := Y.Hj.ex
  restr := Y.Hj.restr
  const := Y.Hj.const
  cls := Y.Hj.cls
  coord := Y.Hj.coord
  trans := fun z hz => by
    obtain ⟨g, hg, hgη, hgB⟩ := Y.Hj.trans (idExtension U.big) z hz
    refine ⟨g, hg, fun h => ?_, fun r c h => ?_⟩
    · have := hgη h; rw [map_extension] at this; exact this
    · have := hgB r c h; simp only [map_extension] at this; exact this
  K' := U.K'
  hval := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
    exact ⟨x, U.le₁ hx, hxr⟩
  sph := U.sph
  isPullback := fun r h A hA hort y a => by
    have hA' : ∀ a l, A a l ∈ Y.Kj := fun a l => by rw [hKj, ← hUF.K']; exact hA a l
    have := Y.divisor_isCartier r h (fun a l => ⟨A a l, hA' a l⟩) (fun y' a' => by
      have := hort (fun b => (y' b : P)) (fun b => by rw [hUF.K', ← hKj]; exact (y' b).2) a'
      exact this) y a
    exact this
  AA := U.AA
  K'_AA := fun x hx => U.aff.2.2.1 hx
  hL := U.hL
  Γ := D.Γ
  iso := D.iso
  fixes := D.isInvariant
  base := fun δ hδ y hy => (D.base δ hδ y hy).1
  cnt := countable U D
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

variable (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j) (F : OrthogonalFrame Y.T.toReductionSetting) (hUF : U.EquivData Y.T.toReductionSetting F)
  (hKj : Y.Kj = Y.T.K') (D : DeckAction U) (hcls : DeckAction.ActionClass U Y.Hj D)

lemma of_algebra : (derivationOf Y U F hUF hKj D hcls).AA = U.AA := rfl
lemma of_group : (derivationOf Y U F hUF hKj D hcls).Γ = D.Γ := rfl
lemma of_exists : (derivationOf Y U F hUF hKj D hcls).ex = Y.Hj.ex := rfl
lemma of_fieldExtension : (derivationOf Y U F hUF hKj D hcls).K' = U.K' := rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
