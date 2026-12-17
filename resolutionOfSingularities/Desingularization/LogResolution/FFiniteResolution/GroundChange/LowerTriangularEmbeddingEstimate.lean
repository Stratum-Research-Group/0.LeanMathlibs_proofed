import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

open Matrix in
private theorem norm_embedding_sub_le_of_lowerTriangular {P Ω : Type u} [NormedField P] [NormedField Ω] [IsUltrametricDist Ω]
    (E : Subfield P) {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) E)
    (tri : ∀ a l, a < l → M a l = 0) (diag : ∀ a, M a a ≠ 0) (M00 : M ⟨0, hm⟩ ⟨0, hm⟩ = 1)
    (i₁ i₂ : P →+* Ω) (hiso : ∀ x, ‖i₁ x‖ = ‖x‖ ∧ ‖i₂ x‖ = ‖x‖)
    (ζ β : Fin m → E) (sg : E) (ρ : ℝ)
    (hζ : ∀ l, ∑ a, ζ a * M a l = β l - if l = ⟨0, hm⟩ then sg else 0)
    (hζρ : ∀ a, ‖((ζ a : E) : P)‖ ≤ ρ)
    (hβ : ∀ l, i₁ (β l : P) = i₂ (β l : P))
    (hN : ∀ a l, ‖(((Matrix.of fun a l => ((M a a)⁻¹ * M a l : E)).map E.subtype).map i₁ *
        (((Matrix.of fun a l => ((M a a)⁻¹ * M a l : E)).map E.subtype).map i₂)⁻¹) a l‖ ≤
        ‖((M a a : E) : P)‖⁻¹ / ‖((M l l : E) : P)‖⁻¹) :
    ‖i₂ (sg : P) - i₁ (sg : P)‖ ≤ ρ := by
  set o : Fin m := ⟨0, hm⟩ with ho
  set mm := (Matrix.of fun a l => ((M a a)⁻¹ * M a l : E)).map E.subtype with hmm
  have hMne : ∀ a, ((M a a : E) : P) ≠ 0 := fun a h => diag a (by exact_mod_cast h)
  have hmm_r : ∀ (i : P →+* Ω) a l, (mm.map i) a l = (i ((M a a : E) : P))⁻¹ * i ((M a l : E) : P) := by
    intro i a l
    simp [mm, Matrix.map_apply, Matrix.of_apply, map_mul, map_inv₀]
  let u : (P →+* Ω) → Fin m → Ω := fun i a => i ((ζ a : E) : P) * i ((M a a : E) : P)
  have hrow : ∀ (i : P →+* Ω) l, (u i ᵥ* mm.map i) l =
      i ((β l : E) : P) - if l = o then i ((sg : E) : P) else 0 := by
    intro i l
    have h := congrArg (fun z : E => i (E.subtype z)) (hζ l)
    simp only [map_sum, map_mul, Subfield.coe_subtype] at h
    have h' : i (((β l - if l = o then sg else 0 : E)) : P) =
        i ((β l : E) : P) - if l = o then i ((sg : E) : P) else 0 := by
      split_ifs <;> simp
    rw [← h', ← h]
    simp only [Matrix.vecMul, dotProduct, hmm_r, u]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : i ((M a a : E) : P) ≠ 0 := (map_ne_zero i).2 (hMne a)
    field_simp
  have hdet : ∀ i : P →+* Ω, IsUnit (mm.map i).det := by
    intro i
    have hlt : (mm.map i).IsLowerTriangular := by
      intro a l hal
      rw [hmm_r, tri a l (by simpa using hal)]
      simp
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    have : ∀ a, (mm.map i) a a = 1 := fun a => by
      rw [hmm_r]; exact inv_mul_cancel₀ ((map_ne_zero i).2 (hMne a))
    rw [Finset.prod_congr rfl (fun a _ => this a)]
    simp
  set d : Ω := i₂ ((sg : E) : P) - i₁ ((sg : E) : P) with hd
  set e : Fin m → Ω := fun l => if l = o then d else 0 with he
  have hV : u i₁ ᵥ* mm.map i₁ - u i₂ ᵥ* mm.map i₂ = e := by
    funext l
    simp only [Pi.sub_apply, hrow, hβ, he, hd]
    split_ifs <;> ring
  have he2 : e ᵥ* mm.map i₂ = e := by
    funext l
    simp only [Matrix.vecMul, dotProduct, he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hmm_r]
    by_cases hl : l = o
    · subst hl; rw [inv_mul_cancel₀ ((map_ne_zero i₂).2 (hMne _))]; simp
    · have hlt : o < l := by
        rw [Fin.lt_def]; have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h); simp [o]; omega
      rw [tri o l hlt]; simp [hl]
  have hkey : u i₁ ᵥ* (mm.map i₁ * (mm.map i₂)⁻¹) - u i₂ = e := by
    have h1 : e ᵥ* (mm.map i₂)⁻¹ = e := by
      conv_lhs => rw [← he2]
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (hdet i₂), Matrix.vecMul_one]
    rw [← h1, ← hV, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (hdet i₂), Matrix.vecMul_one]
  have hd' : d = (u i₁ ᵥ* (mm.map i₁ * (mm.map i₂)⁻¹)) o - u i₂ o := by
    have := congrFun hkey o
    simp only [Pi.sub_apply, he, if_true] at this
    exact this.symm
  have hρ : 0 ≤ ρ := le_trans (norm_nonneg _) (hζρ o)
  have hM0 : ‖((M o o : E) : P)‖ = 1 := by rw [M00]; simp
  rw [hd']
  rw [sub_eq_add_neg]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · simp only [Matrix.vecMul, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
    have hb := hN a o
    rw [hM0, inv_one, div_one] at hb
    have hpos : 0 < ‖((M a a : E) : P)‖ := norm_pos_iff.2 (hMne a)
    simp only [u, norm_mul, (hiso _).1]
    calc ‖((ζ a : E) : P)‖ * ‖((M a a : E) : P)‖ * ‖(mm.map i₁ * (mm.map i₂)⁻¹) a o‖
        ≤ ρ * ‖((M a a : E) : P)‖ * ‖((M a a : E) : P)‖⁻¹ := by gcongr; exact hζρ a
      _ = ρ := by field_simp
  · simp only [norm_neg, u, norm_mul, (hiso _).2, hM0, mul_one]
    exact hζρ o

open Matrix in
private theorem exists_coeffs_mul_eq_sub_and_norm_le {P : Type u} [NormedField P] (E : Subfield P) {m : ℕ} (M : Matrix (Fin m) (Fin m) E)
    (hdet : IsUnit M.det) (x y : Fin m → P) (hx : ∀ a, x a = ∑ l, ((M a l : E) : P) * y l)
    (horth : ∀ c : Fin m → E, ∀ a, ‖((c a : E) : P)‖ ≤ ‖∑ b, ((c b : E) : P) * x b‖)
    (β : Fin m → E) (sg : E) (o : Fin m) (hy0 : y o = 1) (ρ : ℝ)
    (hss : ‖∑ l, ((β l : E) : P) * y l - (sg : P)‖ ≤ ρ) :
    ∃ ζ : Fin m → E, (∀ l, ∑ a, ζ a * M a l = β l - if l = o then sg else 0) ∧
      ∀ a, ‖((ζ a : E) : P)‖ ≤ ρ := by
  set w : Fin m → E := fun l => β l - if l = o then sg else 0 with hw
  have hζ : ∀ l, ∑ a, (w ᵥ* M⁻¹) a * M a l = w l := fun l => by
    have h : w ᵥ* M⁻¹ ᵥ* M = w := by rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    simpa only [vecMul, dotProduct] using congrFun h l
  refine ⟨w ᵥ* M⁻¹, hζ, fun a => ?_⟩
  have hc : ∀ l, ∑ b, (((w ᵥ* M⁻¹) b : E) : P) * ((M b l : E) : P) = ((w l : E) : P) := fun l => by
    have := congrArg E.subtype (hζ l)
    simpa [map_sum] using this
  have hsum : ∑ b, (((w ᵥ* M⁻¹) b : E) : P) * x b = ∑ l, ((β l : E) : P) * y l - (sg : P) := by
    simp only [hx, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hc, hw]
    have : ∀ l, (((β l - if l = o then sg else 0 : E)) : P) * y l =
        ((β l : E) : P) * y l - if l = o then (sg : P) * y o else 0 := fun l => by
      split_ifs with h <;> simp [h, sub_mul]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hy0, mul_one]
  calc ‖(((w ᵥ* M⁻¹) a : E) : P)‖ ≤ ‖∑ b, (((w ᵥ* M⁻¹) b : E) : P) * x b‖ := horth _ a
    _ = ‖∑ l, ((β l : E) : P) * y l - (sg : P)‖ := by rw [hsum]
    _ ≤ ρ := hss

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem norm_anchorValue_diff_le_radius : NormAnchorValueDiffLeRadius k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO Ω _ _ i₁ i₂ tt hiso hZC b
  set E := Y.T.K' with hE
  have hm := Δ.Fr.m_pos
  set o : Fin Δ.Fr.m := ⟨0, hm⟩ with ho
  set x' : Fin Δ.Fr.m → P := fun a => F.x (Fin.cast Δ.em a) with hx'
  set y' : Fin Δ.Fr.m → P := fun l => η (F.h (Fin.cast Δ.em l)) with hy'
  have hx : ∀ a, x' a = ∑ l, ((Δ.Fr.M a l : E) : P) * y' l := fun a => by
    simp only [hx', hy', F.x_eq, Δ.M_eq]
    exact (Fin.sum_congr' (fun l => F.A (Fin.cast Δ.em a) l * η (F.h l)) Δ.em).symm
  have horth : ∀ c : Fin Δ.Fr.m → E, ∀ a, ‖((c a : E) : P)‖ ≤ ‖∑ b, ((c b : E) : P) * x' b‖ := by
    intro c a
    have h := F.orth (fun a' => ((c (Fin.cast Δ.em.symm a') : E) : P)) (fun _ => (c _).2) (Fin.cast Δ.em a)
    have hs : ∑ b : Fin F.M, ((c (Fin.cast Δ.em.symm b) : E) : P) * F.x b = ∑ b, ((c b : E) : P) * x' b := by
      rw [← Fin.sum_congr' _ Δ.em]
      simp [hx']
    rw [hs] at h
    simpa using h
  have hy0 : y' o = 1 := by
    obtain ⟨a0, ha0, h1⟩ := F.one
    have : Fin.cast Δ.em o = a0 := Fin.ext (by simp [ho, ha0])
    simp only [hy', this, h1, map_one]
  have hdet : IsUnit Δ.Fr.M.det := by
    have hlt : Δ.Fr.M.IsLowerTriangular := fun a l hal => Δ.Fr.tri a l (by simpa using hal)
    rw [Matrix.det_of_isLowerTriangular _ hlt, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (Δ.Fr.diag a).2
  set b' := Fin.cast Δ.e''_eq b with hb'
  have hssF : Δ.Fr.ss b = Y.T.an.ss b' := by
    have := Δ.ss_eq b'
    simpa [hb'] using this
  obtain ⟨β, hβ, hβy⟩ : ∃ β : Fin Δ.Fr.m → E, (∀ l, i₁ ((β l : E) : P) = i₂ ((β l : E) : P)) ∧
      ∑ l, ((β l : E) : P) * y' l = η ((Y.T.an.ss b' : _) : K) := by
    have hid := Δ.ss_idx b
    rcases hI : Δ.Fr.ssIdx b with l0 | r
    · rw [hI] at hid
      simp only [Sum.map_inl, Sum.elim_inl] at hid
      refine ⟨fun l => if l = l0 then 1 else 0, fun l => by dsimp only; split_ifs <;> simp, ?_⟩
      rw [← hid, Finset.sum_eq_single l0 (fun l _ hl => by simp [hl]) (by simp)]
      simp [hy']
    · rw [hI] at hid
      simp only [Sum.map_inr, Sum.elim_inr] at hid
      refine ⟨Δ.Fr.a r, fun l => by simpa [Matrix.map_apply] using hZC.2 r l, ?_⟩
      rw [← hid, F.a_eq]
      simp only [hy', Δ.a_eq]
      exact Fin.sum_congr' (fun l => F.a (Fin.cast Δ.M1_eq r) l * η (F.h l)) Δ.em
  have hss : ‖∑ l, ((β l : E) : P) * y' l - ((Δ.Fr.al (Δ.Fr.ss b) : E) : P)‖ ≤ Y.T.an.ρ := by
    rw [hβy, hssF, Δ.al_eq]
    simpa using Y.T.an.al_ss b'
  obtain ⟨ζ, hζ, hζρ⟩ := exists_coeffs_mul_eq_sub_and_norm_le E Δ.Fr.M hdet x' y' hx horth β (Δ.Fr.al (Δ.Fr.ss b)) o hy0 _ hss
  exact norm_embedding_sub_le_of_lowerTriangular E hm Δ.Fr.M Δ.Fr.tri (fun a => (Δ.Fr.diag a).2) Δ.Fr.M00 i₁ i₂ hiso ζ β _ _ hζ hζρ hβ
    hZC.1.2.1

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
