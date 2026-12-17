import Foliation.AllRanks.Global.Stages.ChartIdealDescentProof

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification IdealDescent

universe u

theorem etaleDescentOfIdeals : EtaleDescentOfIdeals.{u} := by
  intro k E _ _ _ hk hk0 hE K hKE CS jA h1 h2 h3
  have H : DescentHypotheses K CS jA := ⟨h1, h2, h3⟩
  refine ⟨localGlobalIdeal K CS jA, ⟨?_, ⟨?_, ?_⟩, ?_⟩, localGlobalIdeal_eq_of_chartFamily CS jA H⟩
  · intro B hB hS
    obtain ⟨c, σ, g, hg, _, rfl⟩ := hS
    have hc : autImage K σ (CS.chart c) ≤ autImage K σ (awayE (CS.chart c) g) := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ (le_awayE _ g)
    refine ⟨exists_ideal_eq_localGlobalIdeal CS jA _, ?_⟩
    rw [localGlobalIdeal_eq_spanIn_of_normal CS jA H hB.1 c σ hc]
    obtain ⟨_, f, hf, hf0⟩ := h1 c
    refine ⟨σ f, subset_spanIn _ _ ⟨f, hf, rfl⟩, ?_⟩
    intro h0
    exact hf0 ((map_eq_zero_iff σ σ.injective).mp h0)
  · intro B hB hS g hg hg0
    obtain ⟨c, σ, g0, _, _, rfl⟩ := hS
    have hc : autImage K σ (CS.chart c) ≤ autImage K σ (awayE (CS.chart c) g0) := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ (le_awayE _ g0)
    have hn' : IsNormalDomE (awayE (autImage K σ (awayE (CS.chart c) g0)) g) :=
      ⟨fg_of_isEtaleOver hB.1.1 (isEtaleOver_awayE _ g hg hg0), isIntClosedInFracE_awayE hB.1.2 hg hg0⟩
    rw [localGlobalIdeal_eq_spanIn_of_normal CS jA H hn' c σ (hc.trans (le_awayE _ g)), localGlobalIdeal_eq_spanIn_of_normal CS jA H hB.1 c σ hc,
      IdealDescent.spanIn_spanIn (le_awayE _ g)]
  · intro B B' hB hB' hS hS' B'' Q'' hQ'' hn'' e e'
    exact spanIn_locE_localGlobalIdeal_eq CS jA H hB hB' hS hS' B'' Q'' hQ'' hn'' e.1 e'.1
  · intro σ' B hB hS
    obtain ⟨c, σ, g0, _, _, rfl⟩ := hS
    have hc : autImage K σ (CS.chart c) ≤ autImage K σ (awayE (CS.chart c) g0) := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ (le_awayE _ g0)
    have hc' : autImage K (σ' * σ) (CS.chart c) ≤ autImage K σ' (autImage K σ (awayE (CS.chart c) g0)) := by
      rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]; exact Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ' hc
    rw [localGlobalIdeal_eq_spanIn_of_normal CS jA H (isNormalDomE_autImage K σ' hB.1) c (σ' * σ) hc', localGlobalIdeal_eq_spanIn_of_normal CS jA H hB.1 c σ hc,
      Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn, Set.image_image]
    rfl

end Foliation.AllRanks.Global.Stages

end
