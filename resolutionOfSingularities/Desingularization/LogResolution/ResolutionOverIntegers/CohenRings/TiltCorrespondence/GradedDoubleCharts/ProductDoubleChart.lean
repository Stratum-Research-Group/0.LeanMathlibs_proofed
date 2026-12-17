import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseOfSpecSubset
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ProductDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime]

theorem productDoubleChartOfProductZariskiChart (Λ κ : Type u) [CommRing Λ] [Field κ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ProductDoubleChartOfProductZariskiChart (p := p) Λ κ := by
  intro K Kh Kb _ _ _ _ _ _ jj r F Fh ι X α AA g D zc zh _hAA hX hg hg0 hDR hσ hP
  obtain ⟨σD, ΦD, hDxs, _hDα, hDt, hDX, hDι, hsp⟩ := hσ
  obtain ⟨I, J, μ, e, lam, phi, h₀, hJ, hun, hlam, hXI, hphi, hind,
    ⟨σh, Φh, hσX, hσt, hσlam, hσphi, hσι, hσxs, _hσα⟩, B₀, hB₀, hh₀, hh₀0, hzh⟩ := hP
  have hZD : zh.A ≤ D.R := le_of_spec_subset hsp
  have hAZ : AA ≤ zh.A := le_of_spec_subset (hX ▸ zh.sub)
  have hιZ : ∀ a : zc.A, ι (a : K) ∈ zh.A := by
    intro a
    rw [hzh]
    refine Algebra.subset_adjoin (Or.inl ?_)
    rw [hB₀]
    exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  classical
  let lam' : Fin r → D.R := fun i => if hi : i ∈ I then ⟨lam i, hZD (hlam i hi).1⟩ else 1
  have hlam' : ∀ i (hi : i ∈ I), ((lam' i : D.R) : Kh) = lam i := by
    intro i hi; simp only [lam', dif_pos hi]
  let phi' : Fin e → D.R := fun k => ⟨phi k, hZD (hphi k).1⟩
  have hind' : (Sum.elim (fun i : {i // i ∈ I} => ((lam' i.1 : D.R) : Kh))
      (Sum.elim (fun i : {i // i ∉ I} => X i.1) (fun k => ((phi' k : D.R) : Kh)))) =
      Sum.elim (fun i : {i // i ∈ I} => lam i.1) (Sum.elim (fun i : {i // i ∉ I} => X i.1) phi) := by
    funext x
    rcases x with i | i | k
    · exact hlam' i.1 i.2
    · rfl
    · rfl
  have hset : {x | ∃ i ∈ I, x = ((lam' i : D.R) : Kh) ∨ x = ((lam' i : D.R) : Kh)⁻¹} =
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} := by
    ext x
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [hlam' i hi] at h⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [hlam' i hi]⟩
  obtain ⟨h₀', hh₀'B, hh₀'0, hDR'⟩ :=
    exists_eq_adjoinInv_of_le (DR := D.R) (Z := zh.A) (B₀ := B₀) hAZ hZD hg hg0 hDR hh₀ hh₀0 hzh
  refine ⟨I, J, μ, e, lam', phi', h₀', hJ, ?_, ?_, ?_, ?_, ?_, ⟨B₀, ?_, hh₀'B, hh₀'0, hDR'⟩,
    ⟨σD.trans σh, ΦD.comp Φh, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl hlJ
    obtain ⟨h0, hi⟩ := hun l hl hlJ
    exact ⟨⟨_, hZD (hιZ (zc.xA l))⟩, isUnit_mk_of_inv_mem _ (hZD hi) h0, rfl⟩
  · intro i hi
    obtain ⟨hA, h0, hiA, heq, l, hl1, hl2⟩ := hlam i hi
    refine ⟨?_, ?_, l, hl1, ?_⟩
    · simp only [lam', dif_pos hi]; exact isUnit_mk_of_inv_mem _ (hZD hiA) h0
    · rw [hlam' i hi]; exact heq
    · rw [hlam' i hi]; exact hl2
  · intro i hi
    obtain ⟨hA, h0, hiA⟩ := hXI i hi
    exact ⟨⟨X i, hZD hA⟩, rfl, isUnit_mk_of_inv_mem _ (hZD hiA) h0⟩
  · intro k; exact (hphi k).2
  · intro P hPz
    rw [hind'] at hPz
    exact hind P hPz
  · rw [hB₀, hset]
  · intro l i hli
    have hxs : σD l ∈ zh.C.xs := (hσxs (σD l)).2 ⟨i, hli⟩
    have hl : l ∈ D.C.xs := (hDxs l).2 hxs
    refine ⟨?_, hl⟩
    rw [hDX l hl]
    exact hσX (σD l) i hli
  · intro l l' hli
    rw [RingHom.comp_apply, hσt (σD l) l' hli, hDt l]
  · intro l i hli
    obtain ⟨x, hx1, hx2⟩ := hσlam (σD l) i hli
    have h := hDι x (lam' i.1) (zh.C.coord (σD l)) (by rw [hlam' i.1 i.2, hx1]) hx2
    rw [h, hDt l]
  · intro l k hlk
    obtain ⟨x, hx1, hx2⟩ := hσphi (σD l) k hlk
    have h := hDι x (phi' k) (zh.C.coord (σD l)) hx1.symm hx2
    rw [h, hDt l]
  · intro a x s₀ hxa hs₀
    have h1 := hσι a ⟨ι (a : K), hιZ a⟩ s₀ rfl hs₀
    have h2 := hDι ⟨ι (a : K), hιZ a⟩ x (Φh s₀) hxa h1
    rw [h2, RingHom.comp_apply]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ProductDoubleChart
