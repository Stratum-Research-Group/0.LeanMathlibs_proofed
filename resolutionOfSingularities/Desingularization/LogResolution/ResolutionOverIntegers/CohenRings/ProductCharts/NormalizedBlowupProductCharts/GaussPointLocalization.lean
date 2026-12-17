import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussValueMultiplicative
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussPoint

namespace TorusGaussPoint

open scoped NNReal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_mul_eq_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {f : K} (hf : f ∈ localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ f * (s : K) = a := by
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isUnitIn_localizationAt (A : Subalgebra k K) (p : Ideal A) {s : A} (hs : s ∉ p) : IsUnitIn (localizationAt A p) (s : K) := by
  refine ⟨le_localizationAt A p s.2, fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem), Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.GaussPointData (G : TorusGrading k K jj) (w : LocalSeminorm k K) (A : Subalgebra k K) : Prop where
  dec : ∀ x ∈ A, ∃ s c, IsHomogeneousDecomposition G x s c ∧ ∀ l, c l ∈ A
  sub : ∀ x ∈ A, x ∈ w.R

variable {G : TorusGrading k K jj} {w : LocalSeminorm k K} {A : Subalgebra k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.GaussPointData.torusGaussValue_mul (H : GaussPointData G w A) {x y : K} (hx : x ∈ A) (hy : y ∈ A) :
    torusGaussValue G w (x * y) = torusGaussValue G w x * torusGaussValue G w y := by
  obtain ⟨s, c, hc, hcA⟩ := H.dec x hx
  obtain ⟨t, d, hd, hdA⟩ := H.dec y hy
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_mul G w hc hd (fun l => H.sub _ (hcA l)) (fun l => H.sub _ (hdA l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.GaussPointData.torusGaussValue_add_le (H : GaussPointData G w A) {x y : K} (hx : x ∈ A) (hy : y ∈ A) :
    torusGaussValue G w (x + y) ≤ max (torusGaussValue G w x) (torusGaussValue G w y) := by
  classical
  obtain ⟨s, c, hc, hcA⟩ := H.dec x hx
  obtain ⟨t, d, hd, hdA⟩ := H.dec y hy
  have hD : IsHomogeneousDecomposition G (x + y) (s ∪ t) (fun l => (if l ∈ s then c l else 0) + (if l ∈ t then d l else 0)) := by
    refine ⟨fun l => add_mem (ite_mem_piece G hc.1 l) (ite_mem_piece G hd.1 l), ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, ← hc.2, ← hd.2]
  have hR : ∀ l, (if l ∈ s then c l else 0) ∈ w.R := fun l => by
    split_ifs
    · exact H.sub _ (hcA l)
    · exact w.R.zero_mem
  have hR' : ∀ l, (if l ∈ t then d l else 0) ∈ w.R := fun l => by
    split_ifs
    · exact H.sub _ (hdA l)
    · exact w.R.zero_mem
  rw [torusGaussValue_eq_sup G w hD, torusGaussValue_eq_sup G w hc, torusGaussValue_eq_sup G w hd, sup_nnValue_eq_sup_ite w c (Finset.subset_union_left (s₂ := t)),
    sup_nnValue_eq_sup_ite w d (Finset.subset_union_right (s₁ := s))]
  refine Finset.sup_le fun l hl => (nnValue_add_le w (hR l) (hR' l)).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun l => nnValue w (if l ∈ s then c l else 0)) hl
  · exact Finset.le_sup (f := fun l => nnValue w (if l ∈ t then d l else 0)) hl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_one (w : LocalSeminorm k K) : torusGaussValue G w 1 = 1 := by
  rw [torusGaussValue_of_mem_piece G w G.one]; exact NNReal.eq w.one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_zero (w : LocalSeminorm k K) : torusGaussValue G w 0 = 0 := by
  rw [torusGaussValue_of_mem_piece G w (zero_mem (G.pc 0)), nnValue_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_algebraMap_le_one (w : LocalSeminorm k K) (c : k) : torusGaussValue G w (algebraMap k K c) ≤ 1 := by
  have h : algebraMap k K c ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
  rw [torusGaussValue_of_mem_piece G w h]
  exact_mod_cast w.triv c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel (H : GaussPointData G w A) : Ideal A where
  carrier := {x | torusGaussValue G w (x : K) = 0}
  zero_mem' := by show torusGaussValue G w ((0 : A) : K) = 0; simp [torusGaussValue_zero]
  add_mem' {x y} hx hy := by
    show torusGaussValue G w ((x + y : A) : K) = 0
    have := H.torusGaussValue_add_le x.2 y.2
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [hx, hy, max_self] at this
    push_cast; exact le_antisymm this bot_le
  smul_mem' a x hx := by
    show torusGaussValue G w ((a • x : A) : K) = 0
    simp only [Set.mem_ofPred_eq] at hx
    rw [smul_eq_mul, Subalgebra.coe_mul, H.torusGaussValue_mul a.2 x.2, hx, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.mem_gaussKernel_iff (H : GaussPointData G w A) (x : A) : x ∈ gaussKernel H ↔ torusGaussValue G w (x : K) = 0 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel_isPrime (H : GaussPointData G w A) : (gaussKernel H).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : A) ∈ gaussKernel H := by rw [h]; trivial
    rw [mem_gaussKernel_iff, Subalgebra.coe_one, torusGaussValue_one] at h1; exact one_ne_zero h1
  · rw [mem_gaussKernel_iff, Subalgebra.coe_mul, H.torusGaussValue_mul x.2 y.2] at hxy
    rcases mul_eq_zero.1 hxy with h | h
    · exact Or.inl h
    · exact Or.inr h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.IsFractionRep (H : GaussPointData G w A) (f : K) (a s : A) : Prop := s ∉ gaussKernel H ∧ f * (s : K) = a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.div_eq_of_isFractionRep (H : GaussPointData G w A) {f : K} {a s a' s' : A} (h : IsFractionRep H f a s) (h' : IsFractionRep H f a' s') :
    torusGaussValue G w (a : K) / torusGaussValue G w (s : K) = torusGaussValue G w (a' : K) / torusGaussValue G w (s' : K) := by
  have hs : torusGaussValue G w (s : K) ≠ 0 := h.1
  have hs' : torusGaussValue G w (s' : K) ≠ 0 := h'.1
  have e : (a : K) * s' = a' * s := by rw [← h.2, ← h'.2]; ring
  have e2 := congrArg (torusGaussValue G w) e
  rw [H.torusGaussValue_mul a.2 s'.2, H.torusGaussValue_mul a'.2 s.2] at e2
  rw [div_eq_div_iff hs hs', e2]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussValue (H : GaussPointData G w A) (f : K) : ℝ :=
  if h : ∃ a s : A, IsFractionRep H f a s then ((torusGaussValue G w (h.choose : K) / torusGaussValue G w (h.choose_spec.choose : K) : ℝ≥0) : ℝ)
  else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussValue_eq_div (H : GaussPointData G w A) {f : K} {a s : A} (h : IsFractionRep H f a s) :
    gaussValue H f = ((torusGaussValue G w (a : K) / torusGaussValue G w (s : K) : ℝ≥0) : ℝ) := by
  have hex : ∃ a s : A, IsFractionRep H f a s := ⟨a, s, h⟩
  unfold gaussValue; rw [dif_pos hex, div_eq_of_isFractionRep H hex.choose_spec.choose_spec h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_isFractionRep_of_mem (H : GaussPointData G w A) {f : K} (hf : f ∈ localizationAt A (gaussKernel H)) : ∃ a s : A, IsFractionRep H f a s := by
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem_localizationAt A (gaussKernel H) (gaussKernel_isPrime H) hf
  exact ⟨a, s, hs, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.mem_localizationAt_of_isFractionRep (H : GaussPointData G w A) {f : K} {a s : A} (h : IsFractionRep H f a s) : f ∈ localizationAt A (gaussKernel H) := by
  have hs0 : (s : K) ≠ 0 := fun h0 => h.1 (by
    rw [mem_gaussKernel_iff, h0, torusGaussValue_zero])
  have hf : f = a * (s : K)⁻¹ := by rw [← h.2]; field_simp
  rw [hf]
  exact Subalgebra.mul_mem _ (le_localizationAt A _ a.2)
    (isUnitIn_localizationAt A (gaussKernel H) h.1).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isFractionRep_self (H : GaussPointData G w A) (x : A) : IsFractionRep H (x : K) x 1 := by
  refine ⟨?_, by simp⟩
  rw [mem_gaussKernel_iff, Subalgebra.coe_one, torusGaussValue_one]; exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussValue_of_mem (H : GaussPointData G w A) {x : K} (hx : x ∈ A) : gaussValue H x = torusGaussValue G w x := by
  rw [gaussValue_eq_div H (isFractionRep_self H ⟨x, hx⟩)]; simp [torusGaussValue_one]

end TorusGaussPoint

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
