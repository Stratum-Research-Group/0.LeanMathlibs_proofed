import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.HasseDerivativeNorm
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberSeries Desingularization.FiniteGeneration.UltrametricBestApproximation Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks

theorem blockNormEqCoeffNorm_of_orthonormalTaylorExpansion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.DeckTransformations.OrthonormalTaylorExpansion.{u}) : BlockNormEqCoeffNorm k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hcard hH3 hst E L Y E' S'' hBC a ha r c h h₀ f hh₀ hf
    ρ hρ
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  set i' : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hi'def
  have hi' : ∀ x, ‖i' x‖ = ‖x‖ := E'.iso
  let a' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0
  have ha' : ∀ m, ‖a' m‖ < 1 := by
    intro m; simp only [a']; split_ifs
    · exact ha _
    · simp
  let T : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (MvPowerSeries.map i').comp Y.tayj
  have hTc : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖ := by
    intro x I
    simp only [T, RingHom.comp_apply, coeff_map, hi']
    exact Y.tayj_le x I
  have hTb : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x) := fun x => ⟨‖x‖, hTc x⟩
  let Xe : L.KKj →+* E'.Q := RestrictTaylor.evalRingHom T hTb a' ha'
  have hXle : ∀ x, ‖Xe x‖ ≤ ‖x‖ := by
    intro x
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha' m).le) _ (hTb x)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hTc x))
  have hXiso : ∀ x, ‖Xe x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, norm_zero, norm_zero]
    refine le_antisymm (hXle x) ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : ‖Xe x‖ * ‖Xe x⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, norm_one]
    have h2 := hXle x⁻¹
    rw [norm_inv] at h2
    have h3 : 1 ≤ ‖Xe x‖ * ‖x‖⁻¹ := h1 ▸ mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h3
    exact h3
  let Ψ : L.Kj →+* E'.Q := Xe.comp (Subfield.inclusion L.Kj_le)
  have hΨ : ∀ x, ‖Ψ x‖ = ‖x‖ := fun x => hXiso _
  let Z : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → E'.Q := fun f => Xe (L.ζ f)
  have hZadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g := by
    intro f g h hh; simp only [Z]; rw [L.ζ_add f g h hh, map_add]
  have hZmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g := by
    intro f g h hh; simp only [Z]; rw [L.ζ_mul f g h hh, map_mul]
  have hZiso : ∀ f, ‖Z f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1 := fun f => (hXiso _).trans (L.ζ_iso f)
  have hZC : ∀ (c : L.Kj) f, f.1 = C c → Z f = Ψ c := by
    intro c f hfc
    simp only [Z, Ψ, RingHom.comp_apply]
    congr 1
    exact Subtype.ext (L.ζ_C c f hfc)
  have hval : ∀ d : ℝ, 0 < d → ∃ μ : L.Kj, ‖μ‖ = d := by
    intro d hd
    obtain ⟨x, hx⟩ := hP.onto d hd.le
    have hmem : E.i x ∈ L.Kj := by
      rw [L.Kj_eq]; exact (le_sup_left : L.K' ≤ L.K' ⊔ _) (L.le₁ x)
    exact ⟨⟨E.i x, hmem⟩, (E.iso x).trans hx⟩
  let g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun s => S.Φ (h₀ s)
  have hgb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s) := fun s => ⟨_, fun I => S.vc.contr (h₀ s) I⟩
  let φ : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun s => fiberSeries L (g s)
  have hφb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (φ s) := fun s => hasBoundedCoeffs_fiberSeries L (hgb s)
  have key := norm_sum_hasseDeriv_le_iff_norm_sum_coeff_le hT L.Kj_sph hval Z hZadd hZmul hZiso Ψ hΨ hZC φ hφb c hρ
  have hR : ∀ I s, Y.taylorPoint E' a (f I s) = Ψ (coeff I (φ s)) := by
    intro I s
    have e : (⟨L.ξ (f I s), L.O_le _⟩ : L.KKj) = Subfield.inclusion L.Kj_le (coeff I (φ s)) :=
      Subtype.ext (coeff_fiberSeries L I (f I s) (hf I s)).symm
    simp only [TaylorData.taylorPoint, Ψ, RingHom.comp_apply]
    rw [← e]
    rfl
  let ξK : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hroot : ∀ x : P, ∃ y, y ^ p = x := by
    have := hP.ac
    intro x
    exact IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have htay : ∀ (G : L.O) (Kx : Fin n →₀ ℕ) (hh : hasseDeriv Kx (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O),
      coeff Kx (Y.tayj (ξK G)) = L.ξ ⟨_, hh⟩ := by
    intro G Kx hh
    refine AnalyticFrames.RootComponentDecomposition.coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξK) (fun G => Y.tayj_c _)
      (fun m hm => ?_) hroot G Kx hh
    have e : ξK ⟨X m, hm⟩ = L.εj m := Subtype.ext (L.εj_eq m ⟨X m, hm⟩ rfl).symm
    rw [RingHom.comp_apply, e, Y.tayj_ε, L.εj_eq m ⟨X m, hm⟩ rfl]
  have hΦb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S''.Φ (h s)) := fun s => ⟨_, fun I => S''.vc.contr (h s) I⟩
  have hL : ∀ J s, Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J) = Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ := by
    intro J s
    let G : L.O := ⟨hasseDeriv (Finsupp.mapDomain Subtype.val J) (g s), (L.O_eq _).2 (hasBoundedCoeffs_hasseDeriv _ (hgb s))⟩
    have hz : L.ζ ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ = ξK G :=
      Subtype.ext (boundedSeriesEmbedding_hasseDeriv_fiberSeries L (hgb s) J (hasBoundedCoeffs_hasseDeriv J (hφb s)) G rfl)
    have hF'b : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T (ξK G)) := hTb _
    have hev : Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (T (ξK G)) 0) := by
      simp only [Z, hz]
      show Desingularization.NonarchimedeanAnalysis.evalTsum a' (T (ξK G)) = _
      have h1 := NormDetectingFibers.evalTsum_fiberAt hj (b := (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → E'.Q)) ha (fun _ => by simp) hF'b
      have h2 : NormDetectingFibers.gluePoint a (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → E'.Q) = a' := rfl
      rw [h2] at h1
      rw [← h1, Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
      rfl
    rw [hev]
    congr 1
    ext B
    have hY : ((h s : K)) ∈ Y.S.M := hBC.1 ▸ (h s).2
    have hΦ := hBC.2 ⟨_, hY⟩ (h s) rfl
    rw [AnalyticFrames.BlockHomogeneity.coeff_fiberCoeff, AnalyticFrames.BlockHomogeneity.coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero, hΦ]
    simp only [T, RingHom.comp_apply, coeff_map]
    congr 1
    have hdisj : ∀ t, (Finsupp.mapDomain (Fin.castLE hj) B) t = 0 ∨
        (Finsupp.mapDomain Subtype.val J) t = 0 := by
      intro t
      by_cases ht : (t : ℕ) < j
      · right
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t', rfl⟩; exact absurd t'.2 (by omega))
      · left
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨m, rfl⟩
        exact ht (by simp [Fin.val_castLE, m.2])
    have hh : hasseDeriv (Finsupp.mapDomain (Fin.castLE hj) B) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := by
      rw [L.O_eq]; exact hasBoundedCoeffs_hasseDeriv _ ((L.O_eq _).1 G.2)
    rw [htay G _ hh]
    have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.mapDomain (Fin.castLE hj) B + Finsupp.mapDomain Subtype.val J) (g s)) :=
      hasBoundedCoeffs_hasseDeriv _ (hgb s)
    rw [Y.Φ_eq (h₀ s) ⟨_, hY⟩ _ ⟨_, (L.O_eq _).2 hb2⟩ (hh₀ s).symm rfl]
    congr 1
    apply Subtype.ext
    show hasseDeriv _ (g s) = hasseDeriv _ (hasseDeriv _ (g s))
    exact (hasseDeriv_hasseDeriv_of_disjoint _ _ hdisj _).symm
  have hbsum : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj a (S''.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (NormDetectingFibers.hasBoundedCoeffs_fiberAt hj ha (hΦb s))
  have hcoeffB : ∀ J, coeff J (∑ s, c s • restrictToFiberAt hj a (S''.Φ (h s))) =
      ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J) := by
    intro J; simp only [map_sum, coeff_smul]; rfl
  have hblk : blockNorm S'' hj a c h ≤ ρ ↔ ∀ J, ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J)‖ ≤ ρ := by
    show Desingularization.NonarchimedeanAnalysis.supNorm _ ≤ ρ ↔ _
    constructor
    · intro hle J; rw [← hcoeffB]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbsum J).trans hle
    · intro H; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun J => by rw [hcoeffB]; exact H J
  rw [hblk]
  simp only [hL, hR]
  exact key

end Desingularization.LogResolution.DeckTransformations
