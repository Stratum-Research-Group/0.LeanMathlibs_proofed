import Desingularization.SemistableReduction.InitialFrames.ResiduePowerExpansion
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n n' j m : ℕ} {η : K →ₐ[k] P}

set_option maxHeartbeats 800000 in
theorem isAlgebraic_residue_mul_apply (T : HullSetting p η n n' j m) (hRF : RestrictionIsometric k p) (hEssFiniteType : Algebra.EssFiniteType k K)
    (g : K) (c0 : P) (hc0K : c0 ∈ T.K') (hx1 : ‖c0 * η g‖ = 1) :
    IsAlgebraic (residueSubfield T.K') (residue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) := by
  classical
  by_contra htr
  obtain ⟨hadd, hbdd, hK', -, hrestr⟩ := hRF K P η n n' j m T hEssFiniteType
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero, mul_zero, norm_zero] at hx1; exact zero_ne_one hx1
  have hc0 : c0 ≠ 0 := by rintro rfl; rw [zero_mul, norm_zero] at hx1; exact zero_ne_one hx1
  let resH : T.KK →+* MvPowerSeries (Fin m) P :=
    { toFun := T.restriction
      map_one' := by rw [hK' 1 T.K'.one_mem]; exact map_one C
      map_mul' := fun x y => (hadd x y).2
      map_zero' := by rw [hK' 0 T.K'.zero_mem]; exact map_zero C
      map_add' := fun x y => (hadd x y).1 }
  have hresH : ∀ x, resH x = T.restriction x := fun _ => rfl
  have hres_eta : ∀ h : K, T.restriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := fun h => T.lift_L h
  obtain ⟨y, hy, hGauss⟩ := T.indep
  have hrep : ∀ l, ∃ (nl : ℕ) (f : Fin nl → T.K') (hh : Fin nl → K),
      y l = ∑ i, (f i : P) • T.H.ex ⟨hh i, trivial⟩ := by
    intro l
    obtain ⟨nl, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hy l).1
    choose hh' hhh using fun i => (gg i).2
    refine ⟨nl, f, fun i => (hh' i : K), ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hhh i]; rfl
  choose nl f hh hyrep using hrep
  let YK : Fin m → T.KK := fun l =>
    ∑ i, (⟨(f l i : P), T.le₂ (f l i).2⟩ : T.KK) * ⟨η (hh l i), T.L_le _⟩
  have hresY : ∀ l, T.restriction (YK l) = y l := by
    intro l
    rw [← hresH, map_sum, hyrep l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hresH, hresH, hK' _ (f l i).2, hres_eta, MvPowerSeries.smul_eq_C_mul]
  have hcoe : ∀ l, ((YK l : T.KK) : P) = ∑ i, (f l i : P) * η (hh l i) := by
    intro l; simp only [YK]; push_cast; rfl
  have hYAA : ∀ l, ((YK l : T.KK) : P) ∈ T.toTangentSetting.adjoinClosure := by
    intro l
    let R := Subring.closure ((T.K' : Set P) ∪ Set.range η)
    have : ((YK l : T.KK) : P) ∈ R := by
      rw [hcoe]
      exact R.sum_mem fun i _ => R.mul_mem (Subring.subset_closure (Or.inl (f l i).2))
        (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
    exact subset_closure this
  have hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l) := fun l => hresY l ▸ hrestr (YK l) (hYAA l)
  let xK : T.KK := ⟨c0, T.le₂ hc0K⟩ * ⟨η g, T.L_le g⟩
  have hρ : T.restriction xK = C c0 * T.H.ex ⟨g, trivial⟩ := by
    rw [← hresH, map_mul, hresH, hresH, hK' _ hc0K, hres_eta]
  have h0 : constantCoeff (T.restriction xK) = ((⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) := (hbdd xK).2.1
  have hI : ∀ I, I ≠ 0 → ‖coeff I (T.restriction xK)‖ < 1 := by
    intro I hI
    rw [hρ, coeff_C_mul, norm_mul]
    have hne : (⟨g, trivial⟩ : (⊤ : IntermediateField k K)) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    have := T.H.cls ⟨g, trivial⟩ hne I hI
    rw [← hx1, norm_mul]
    exact mul_lt_mul_of_pos_left this (norm_pos_iff.2 hc0)
  let W : Option (Fin m) → P := fun o => Option.elim o (c0 * η g) fun l => ((YK l : T.KK) : P)
  obtain ⟨z, -, hzsep⟩ := T.ysep
  have hWalg : ∀ o, IsAlgebraic (IntermediateField.adjoin T.K' (range fun i => η (z i))) (W o) := by
    intro o
    cases o with
    | none =>
      have := isAlgebraic_sum_mul_apply η T.B₀ T.K' z T.B₀_le hzsep (n := 1) (fun _ => ⟨c0, hc0K⟩) (fun _ => g)
      simpa [W] using this
    | some l =>
      have := isAlgebraic_sum_mul_apply η T.B₀ T.K' z T.B₀_le hzsep (f l) (hh l)
      simp only [W, Option.elim]; rw [hcoe]; exact this
  have hni := not_algebraicIndependent_of_isAlgebraic T.K' _ W hWalg
  rw [algebraicIndependent_iff] at hni
  push_neg at hni
  obtain ⟨Fp, hFp0, hFpne⟩ := hni
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hFpne
  obtain ⟨J₁, hJ₁mem, hJ₁max⟩ := Fp.support.exists_max_image (fun J => ‖((Fp.coeff J : T.K') : P)‖)
    ⟨d, MvPolynomial.mem_support_iff.2 hd⟩
  set μ : P := ((Fp.coeff J₁ : T.K') : P) with hμ
  have hμ0 : μ ≠ 0 := by
    have := MvPolynomial.mem_support_iff.1 hJ₁mem
    intro h; exact this (Subtype.ext h)
  have hco : ∀ J, ‖μ⁻¹ * ((Fp.coeff J : T.K') : P)‖ ≤ 1 := by
    intro J
    rw [norm_mul, norm_inv]
    by_cases hJ : J ∈ Fp.support
    · exact inv_mul_le_one_of_le₀ (hJ₁max J hJ) (norm_nonneg _)
    · rw [MvPolynomial.notMem_support_iff.1 hJ]; simp
  let Fo : MvPolynomial (Option (Fin m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
    ∑ J ∈ Fp.support, MvPolynomial.monomial J ⟨μ⁻¹ * ((Fp.coeff J : T.K') : P), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hco J)⟩
  have hFoc : ∀ J, ((Fo.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = μ⁻¹ * ((Fp.coeff J : T.K') : P) := by
    intro J
    simp only [Fo, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp
  have hFK : ∀ J, ((Fo.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ T.K' := fun J => by
    rw [hFoc]; exact T.K'.mul_mem (T.K'.inv_mem (Fp.coeff J₁).2) (Fp.coeff J).2
  have hF1 : ‖((Fo.coeff J₁ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1 := by
    rw [hFoc, ← hμ, inv_mul_cancel₀ hμ0, norm_one]
  have hne := eval₂_ne_zero_of_transcendental_residue T.K' y hyR (fun l => (hy l).2) hGauss (T.restriction xK)
    ⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩ h0 hI htr Fo hFK J₁ hF1
  apply hne
  let WK : Option (Fin m) → T.KK := fun o => Option.elim o xK YK
  let incl : T.K' →+* T.KK := Subfield.inclusion T.le₂
  have hzeroKK : MvPolynomial.eval₂ incl WK Fp = 0 := by
    apply Subtype.val_injective
    have e1 := MvPolynomial.eval₂_comp_left T.KK.subtype incl WK Fp
    change T.KK.subtype (MvPolynomial.eval₂ incl WK Fp) = T.KK.subtype 0
    rw [e1, map_zero]
    have hc : T.KK.subtype.comp incl = algebraMap T.K' P := by ext a; rfl
    have hw : (T.KK.subtype ∘ WK) = W := by
      funext o; cases o <;> rfl
    rw [hc, hw, ← MvPolynomial.aeval_def]; exact hFp0
  have hres0 := congrArg resH hzeroKK
  rw [MvPolynomial.eval₂_comp_left, map_zero] at hres0
  have hc2 : resH.comp incl = C.comp T.K'.subtype := by
    refine RingHom.ext fun a => ?_
    exact hK' (incl a) a.2
  have hw2 : (resH ∘ WK) = fun o => Option.elim o (T.restriction xK) y := by
    funext o; cases o with
    | none => rfl
    | some l => exact hresY l
  rw [hc2, hw2] at hres0
  have hmap : Fo.map unitBallSubtype = MvPolynomial.C μ⁻¹ * Fp.map T.K'.subtype := by
    ext J
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, unitBallSubtype_apply, hFoc]; rfl
  rw [hmap, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map, hres0, mul_zero]

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
