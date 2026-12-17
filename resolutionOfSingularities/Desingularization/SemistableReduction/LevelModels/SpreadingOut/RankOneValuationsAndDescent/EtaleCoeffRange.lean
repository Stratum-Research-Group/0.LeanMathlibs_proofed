import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentToSubring
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormallyUnramifiedOrderIdeal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift

theorem coeff_mem_range_of_etale {K R₁ B' : Type u} {σ : Type} [CommRing K] [CommRing R₁] [CommRing B'] (ι : R₁ →+* K)
    (hι : Function.Injective ι) (s' : MvPolynomial σ R₁ →+* B') (hs : s'.Etale) (φ : B' →+* MvPowerSeries σ K)
    (hφ : ∀ p : MvPolynomial σ R₁, φ (s' p) = MvPowerSeries.map ι (p : MvPowerSeries σ R₁))
    (c₀ : B' →+* R₁) (h0 : ∀ z, constantCoeff (φ z) = ι (c₀ z)) (z : B') (d : σ →₀ ℕ) :
    coeff d (φ z) ∈ Set.range ι := by
  let _ := s'.toAlgebra
  have hE : Algebra.Etale (MvPolynomial σ R₁) B' := hs
  set n := d.degree + 1 with hn
  let T := MvPowerSeries σ R₁ ⧸ EtaleDescent.idealOfOrderGe σ R₁ n
  let m : MvPowerSeries σ R₁ →+* T := Ideal.Quotient.mk _
  let _ : Algebra (MvPolynomial σ R₁) T := (m.comp MvPolynomial.coeToMvPowerSeries.ringHom).toAlgebra
  let _ : Algebra (MvPolynomial σ R₁) R₁ := (MvPolynomial.constantCoeff (σ := σ) (R := R₁)).toAlgebra
  let gR : T →+* R₁ := Ideal.Quotient.lift _ (constantCoeff (σ := σ) (R := R₁)) (by
    intro F hF
    have := hF 0 (by simp [hn])
    simpa using this)
  have hgm : ∀ F, gR (m F) = constantCoeff F := fun F => rfl
  let gA : T →ₐ[MvPolynomial σ R₁] R₁ := { gR with
    commutes' := fun r => by
      show gR (m (r : MvPowerSeries σ R₁)) = MvPolynomial.constantCoeff r
      rw [hgm, ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]; rfl }
  let fA : B' →ₐ[MvPolynomial σ R₁] R₁ := { c₀ with
    commutes' := fun r => by
      show c₀ (s' r) = MvPolynomial.constantCoeff r
      apply hι
      rw [← h0, hφ, ← coeff_zero_eq_constantCoeff_apply, coeff_map, MvPolynomial.coeff_coe]; rfl }
  have hsurj : Function.Surjective gA := fun r => ⟨m (C r), by show gR (m (C r)) = r; rw [hgm]; simp⟩
  have hker : RingHom.ker (gA : T →+* R₁) ≤ (EtaleDescent.idealOfOrderGe σ R₁ 1).map m := by
    intro x hx
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.mem_map_of_mem _ fun e he => ?_
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
    rw [he0, coeff_zero_eq_constantCoeff_apply]
    exact hx
  have hnil : IsNilpotent (RingHom.ker (gA : T →+* R₁)) := by
    refine ⟨n, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    refine (Ideal.pow_right_mono hker n).trans ?_
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro F hF
    exact Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem).mpr (EtaleDescent.idealOfOrderGe_one_pow_le σ R₁ n hF))
  let ψ : B' →ₐ[MvPolynomial σ R₁] T := Algebra.FormallySmooth.liftOfSurjective fA gA hsurj hnil
  have hψ : ∀ x, gR (ψ x) = c₀ x := fun x =>
    congrArg (fun f : B' →ₐ[MvPolynomial σ R₁] R₁ => f x) (Algebra.FormallySmooth.comp_liftOfSurjective fA gA hsurj hnil)
  let TK := MvPowerSeries σ K ⧸ EtaleDescent.idealOfOrderGe σ K n
  let mK : MvPowerSeries σ K →+* TK := Ideal.Quotient.mk _
  let μ : T →+* TK := Ideal.Quotient.lift _ (mK.comp (MvPowerSeries.map ι)) (by
    intro F hF
    refine (Ideal.Quotient.eq_zero_iff_mem).mpr fun e he => ?_
    rw [coeff_map, hF e he, map_zero])
  have hμm : ∀ F, μ (m F) = mK (MvPowerSeries.map ι F) := fun F => rfl
  let _ : Algebra (MvPolynomial σ R₁) TK := ((mK.comp φ).comp s').toAlgebra
  let g₁ : B' →ₐ[MvPolynomial σ R₁] TK := { (mK.comp φ) with commutes' := fun r => rfl }
  let g₂ : B' →ₐ[MvPolynomial σ R₁] TK := { (μ.comp (ψ : B' →+* T)) with
    commutes' := fun r => by
      show μ (ψ (algebraMap _ _ r)) = mK (φ (s' r))
      rw [ψ.commutes, hφ]; rfl }
  have hN : IsNilpotent ((EtaleDescent.idealOfOrderGe σ K 1).map mK) := by
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact EtaleDescent.idealOfOrderGe_one_pow_le σ K n
  have hg : g₁ = g₂ := Algebra.FormallyUnramified.ext _ hN fun x => by
    obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective (ψ x)
    rw [Ideal.Quotient.eq]
    show mK (φ x) - μ (ψ x) ∈ _
    rw [← hG]
    show mK (φ x) - mK (MvPowerSeries.map ι G) ∈ _
    rw [← map_sub]
    refine Ideal.mem_map_of_mem _ fun e he => ?_
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
    have h1 : constantCoeff G = c₀ x := by rw [← hψ x, ← hG]; rfl
    rw [he0, map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, ← h1,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
  obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective (ψ z)
  have h2 : mK (φ z) = mK (MvPowerSeries.map ι G) := by
    have := congrArg (fun f : B' →ₐ[MvPolynomial σ R₁] TK => f z) hg
    show mK (φ z) = μ (m G)
    rw [show m G = ψ z from hG]; exact this
  have h3 := (Ideal.Quotient.eq.mp h2) d (by omega)
  rw [map_sub, sub_eq_zero, coeff_map] at h3
  exact ⟨_, h3.symm⟩

end Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift
