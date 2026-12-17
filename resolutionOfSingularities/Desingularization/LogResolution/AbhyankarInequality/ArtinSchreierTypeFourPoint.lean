import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.NearConstantCoefficient
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization

theorem artinSchreierTypeFourPoint_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w)
    (hHBasic : HenselizationBasicProperties k Ω w) (hHensel1 : HenselNewtonOneVariable k Ω w) (hT4Facts : TypeFourPointProperties k Ω w)
    (hArtinSchreierReductionAtCenter : ArtinSchreierReduction.{u} p) (hCL : LocalMonomialization.HenselizationEqOfCloseApprox k Ω w) : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p := by
  intro C F T y hC hF hρ hun hyF hyf
  have : CharP Ω p := ArtinSchreierApproximation.charP_of_charP_baseField (k := k) p
  have : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  have : IsAlgClosed C := hC
  set L : IntermediateField k Ω := C ⊔ k⟮T⟯ with hLdef
  have hFh : ∀ x, x ∈ F ↔ x ∈ Desingularization.henselization w L := fun x => Set.ext_iff.1 hF x
  have hLF : ∀ x ∈ L, x ∈ F := fun x hx => (hFh x).2 ((hHBasic L).2.1 hx)
  have hCL' : C ≤ L := le_sup_left
  have hTL : T ∈ L := (le_sup_right : k⟮T⟯ ≤ L) (mem_adjoin_simple_self k T)
  have hfar : ∀ c ∈ C, LocalMonomialization.valDist w T C < w (T - c) := fun c hc =>
    lt_of_le_of_ne (HenselizationField.valDist_le_valuation_sub w T C hc) (Ne.symm (hun c hc))
  obtain ⟨h41, h42, h43, -⟩ := hT4Facts C T hC ⟨hρ, hun⟩
  obtain ⟨G, hGC, hG⟩ := h43 (y ^ p - y) ((hFh _).1 hyf) 1 one_pos
  obtain ⟨P, hP⟩ := ArtinSchreierApproximation.exists_map_eq_of_coeff_mem G hGC
  have hGT : G.eval T ∈ F := hLF _ (by rw [← hP]; exact ArtinSchreierApproximation.eval_map_mem_of_le hCL' hTL P)
  obtain ⟨e, he, hep⟩ := ArtinSchreierApproximation.exists_pow_sub_self_eq_of_valuation_lt_one w p hHBasic hHensel1 L
    ((hFh _).1 (F.sub_mem hyf hGT)) hG
  have heF : e ∈ F := (hFh e).2 he
  obtain ⟨N, J, b, B, hbB, hvan, hdec, hsum⟩ := hArtinSchreierReductionAtCenter C P
  choose R hR using hdec
  have hRF : ∀ c, ((R c).map (algebraMap C Ω)).eval T ∈ F := fun c =>
    hLF _ (ArtinSchreierApproximation.eval_map_mem_of_le hCL' hTL _)
  have hQL : ∀ c : C, (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) ∈ L := fun c =>
    L.sum_mem fun i _ => L.mul_mem (hCL' (b i c).2) (pow_mem (L.sub_mem hTL (hCL' c.2)) i)
  have hdecT : ∀ c : C, G.eval T = (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) +
      ((R c).map (algebraMap C Ω)).eval T ^ p - ((R c).map (algebraMap C Ω)).eval T := by
    intro c
    rw [← hP, hR c]
    simp [Polynomial.map_sum, eval_finsetSum]
  set yc : C → Ω := fun c => y - e - ((R c).map (algebraMap C Ω)).eval T with hyc
  have hyc_wp : ∀ c, (yc c) ^ p - yc c = ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i := by
    intro c
    have h1 := hdecT c
    simp only [hyc]
    rw [sub_pow_char, sub_pow_char]
    linear_combination (-1 : Ω) * hep + h1
  have hycF : ∀ c, yc c ∉ F := fun c h => hyF (by
    have : y = yc c + e + ((R c).map (algebraMap C Ω)).eval T := by simp only [hyc]; ring
    rw [this]; exact F.add_mem (F.add_mem h heF) (hRF c))
  have hnot : ∀ c : C, 1 ≤ w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) := by
    intro c
    by_contra hlt
    push Not at hlt
    obtain ⟨e', he', he'p⟩ := ArtinSchreierApproximation.exists_pow_sub_self_eq_of_valuation_lt_one w p hHBasic hHensel1 L
      ((hHBasic L).2.1 (hQL c)) hlt
    have h2 : (yc c - e') ^ p = yc c - e' := by
      rw [sub_pow_char]; linear_combination hyc_wp c - he'p
    have hm := ArtinSchreierApproximation.mem_of_pow_char_eq_self p F h2
    exact hycF c (by simpa using F.add_mem hm ((hFh e').2 he'))
  obtain ⟨s₀, hs₀, hconst⟩ := ArtinSchreierApproximation.exists_valuation_coeff_const_near w p C T _ h42 N J b B hbB hvan
  obtain ⟨c, -, hu1, hη⟩ := ArtinSchreierApproximation.exists_dominant_linear_coeff_reducedPolynomialAt w p hw C T _ hρ h41 hfar N J b hvan s₀ hs₀ hconst hsum
    (fun c _ => hnot c)
  set u : Ω := (b 1 c : Ω) with hudef
  set Sv := ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i with hSvdef
  have hwu : 0 < w u := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w u) with h | h
    · rw [← h, zero_mul] at hu1; exact absurd hu1 (by norm_num)
    · exact h
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hwu; exact lt_irrefl _ hwu
  have huC : u ∈ C := (b 1 c).2
  set T' : Ω := Sv / u + c with hT'def
  have hT'T : w (T' - T) < LocalMonomialization.valDist w T C := by
    have : T' - T = (Sv - u * (T - c)) / u := by rw [hT'def]; field_simp; ring
    rw [this, map_div₀, div_lt_iff₀ hwu]; exact hη.trans_eq (mul_comm _ _)
  have hT'L : T' ∈ L := L.add_mem (L.div_mem (hQL c) (hCL' huC)) (hCL' c.2)
  have hcl := hCL C T T' hC ((hHBasic L).2.1 hT'L) hT'T
  have hfarT' : ∀ e' ∈ C, w (T' - e') = w (T - e') := fun e' he' => by
    have : T' - e' = (T - e') + (T' - T) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (hT'T.trans (hfar e' he'))]
  have hSv : ∀ d : Ω, Sv - d = u * (T' - (c + d / u)) := fun d => by
    rw [hT'def]; field_simp; ring
  refine ⟨yc c, ?_, ArtinSchreierApproximation.valDist_pos_and_ne_of_artinSchreier w p C hC (yc c) Sv (hyc_wp c) ?_ ?_⟩
  · have hF' : F ≤ F ⊔ k⟮y⟯ := le_sup_left
    have hyF' : yc c ∈ F ⊔ k⟮y⟯ := by
      have hy : y ∈ F ⊔ k⟮y⟯ := (le_sup_right : k⟮y⟯ ≤ _) (mem_adjoin_simple_self k y)
      exact (F ⊔ k⟮y⟯).sub_mem ((F ⊔ k⟮y⟯).sub_mem hy (hF' heF)) (hF' (hRF c))
    have hCF : C ≤ F := fun x hx => hLF x (hCL' hx)
    have h1 : C ⊔ k⟮yc c⟯ ≤ F ⊔ k⟮y⟯ := sup_le (hCF.trans hF') (adjoin_simple_le_iff.2 hyF')
    obtain ⟨⟨E', hE'⟩, hsub', -⟩ := hHBasic (C ⊔ k⟮yc c⟯)
    have hyc' : yc c ∈ C ⊔ k⟮yc c⟯ := (le_sup_right : k⟮yc c⟯ ≤ _) (mem_adjoin_simple_self k (yc c))
    have hT'y : C ⊔ k⟮T'⟯ ≤ C ⊔ k⟮yc c⟯ := sup_le le_sup_left (adjoin_simple_le_iff.2 (by
      rw [hT'def, hSvdef, ← hyc_wp c]
      exact add_mem (div_mem (sub_mem (pow_mem hyc' p) hyc') (le_sup_left (a := C) huC))
        (le_sup_left (a := C) c.2)))
    have hE'm : ∀ x, x ∈ E' ↔ x ∈ Desingularization.henselization w (C ⊔ k⟮yc c⟯) := fun x => Set.ext_iff.1 hE' x
    have hFE' : ∀ x ∈ F, x ∈ E' := fun x hx => by
      have h3 : x ∈ Desingularization.henselization w L := (hFh x).1 hx
      rw [← hcl] at h3
      exact (hE'm x).2 ((hHBasic (C ⊔ k⟮yc c⟯)).2.2.1 (C ⊔ k⟮T'⟯) (fun z hz => hsub' (hT'y hz)) h3)
    have h2 : F ⊔ k⟮y⟯ ≤ E' := sup_le (fun x hx => hFE' x hx) (adjoin_simple_le_iff.2 (by
      have : y = yc c + e + ((R c).map (algebraMap C Ω)).eval T := by simp only [hyc]; ring
      rw [this]
      exact E'.add_mem (E'.add_mem ((hE'm _).2 (hsub' hyc')) (hFE' e heF)) (hFE' _ (hRF c))))
    apply Set.Subset.antisymm
    · exact (hHBasic (F ⊔ k⟮y⟯)).2.2.1 _ (fun z hz => (hHBasic (F ⊔ k⟮y⟯)).2.1 (h1 hz))
    · exact (hHBasic (C ⊔ k⟮yc c⟯)).2.2.1 _ (fun z hz => (hE'm z).1 (h2 hz))
  · intro d hd
    have hmem : (c : Ω) + d / u ∈ C := C.add_mem c.2 (C.div_mem hd huC)
    rw [hSv, map_mul, hfarT' _ hmem]
    exact hu1.trans_lt (mul_lt_mul_of_pos_left (hfar _ hmem) hwu)
  · intro d hd
    have hmem : (c : Ω) + d / u ∈ C := C.add_mem c.2 (C.div_mem hd huC)
    obtain ⟨e'', he''C, he''⟩ := h41 _ (hfar _ hmem)
    refine ⟨u * (e'' - c), C.mul_mem huC (C.sub_mem he''C c.2), ?_⟩
    have : Sv - u * (e'' - c) = u * (T' - e'') := by rw [hT'def]; field_simp; ring
    rw [this, hSv, map_mul, map_mul, hfarT' _ he''C, hfarT' _ hmem]
    exact mul_lt_mul_of_pos_left he'' hwu

end Desingularization.LogResolution.Henselization
