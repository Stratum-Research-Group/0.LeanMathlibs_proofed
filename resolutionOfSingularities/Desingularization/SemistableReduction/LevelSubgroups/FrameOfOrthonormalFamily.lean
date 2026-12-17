import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalSpanningExtension
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma linearIndependent_of_isOrthonormal {t : ℕ} {b : Fin t → P} (hb : IsOrthonormal K' b) : LinearIndependent K' b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hle := hb.2 (fun i => (g i : P)) (fun i => (g i).2) i
  have h0 : ∑ i, (g i : P) * b i = 0 := hg
  rw [h0, norm_zero] at hle
  exact Subtype.ext (norm_le_zero_iff.1 hle)

lemma mem_span_of_inSpan {t : ℕ} {b : Fin t → P} {z : P} (hz : InSpan K' b z) :
    z ∈ Submodule.span K' (Set.range b) :=
  mem_of_inSpan (V := Submodule.span K' (Set.range b)) (fun l => Submodule.subset_span ⟨l, rfl⟩) hz

end

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

theorem exists_frame_extending_orthonormal {r : ℕ} (h : Fin r → M) {d : ℕ} (y : Fin d → P) (hy : IsOrthonormal S.K' y)
    (hyV : ∀ k, InSpan S.K' (fun s => η (h s)) (y k)) :
    ∃ (D : ℕ) (hd : d ≤ D) (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P), (∀ a l, A a l ∈ S.K') ∧
      IsOrthonormal S.K' (fun t => ∑ l, A t l * η (h' l)) ∧
      (∀ k, ∑ l, A (Fin.castLE hd k) l * η (h' l) = y k) ∧
      ∀ s, InSpan S.K' (fun t => ∑ l, A t l * η (h' l)) (η (h s)) := by
  classical
  set V := Submodule.span S.K' (Set.range fun s => η (h s)) with hV
  have hgen : ∀ s, η (h s) ∈ V := fun s => Submodule.subset_span ⟨s, rfl⟩
  obtain ⟨D, hd, x, hxe, hx, hxV, hsp⟩ := exists_orthonormal_extension_spanning_family S.sph S.hval r (fun s => η (h s)) hgen d y hy
    fun k => mem_of_inSpan hgen (hyV k)
  have hspan : Submodule.span S.K' (Set.range x) = V := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨t, rfl⟩; exact hxV t
    · rintro _ ⟨s, rfl⟩; exact mem_span_of_inSpan (hsp s)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent S.K' (Set.range fun s => η (h s))
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  haveI : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = D := by
    have h1 := finrank_span_eq_card hbli
    have h2 := finrank_span_eq_card (linearIndependent_of_isOrthonormal hx)
    rw [Subtype.range_coe] at h1
    rw [hbspan, ← hV] at h1
    rw [hspan, Fintype.card_fin] at h2
    rw [← h1, h2]
  set e : Fin D ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ l : Fin D, ∃ s, η (h s) = (e l : P) := fun l => by
    obtain ⟨s, hs⟩ := hbsub (e l).2; exact ⟨s, hs⟩
  choose sl hsl using hpre
  set h' : Fin D → M := fun l => h (sl l)
  have hh' : (fun l => η (h' l)) = (Subtype.val : b → P) ∘ e := funext fun l => hsl l
  have hspan' : Submodule.span S.K' (Set.range fun l => η (h' l)) = V := by
    rw [hh', Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe, hbspan]
  have hA : ∀ t, ∃ c : Fin D → S.K', ∑ l, c l • η (h' l) = x t := fun t => by
    have hmem : x t ∈ Submodule.span S.K' (Set.range fun l => η (h' l)) := by
      rw [hspan']; exact hxV t
    exact (Submodule.mem_span_range_iff_exists_fun S.K').1 hmem
  choose c hc using hA
  have hxA : ∀ t, ∑ l, (c t l : P) * η (h' l) = x t := hc
  refine ⟨D, hd, h', fun t l => c t l, fun a l => (c a l).2, ?_, fun k => ?_, fun s => ?_⟩
  · simp only [hxA]; exact hx
  · simp only [hxA]; exact hxe k
  · simp only [hxA]; exact hsp s

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
