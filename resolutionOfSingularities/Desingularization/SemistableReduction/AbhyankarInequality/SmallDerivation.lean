import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.PPowField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] [CharP Ω p]
variable (w : Valuation Ω ℝ≥0) (l : IntermediateField k Ω) (a : Ω) (δ : ℝ≥0)

def HasSmallDerivation (K' : IntermediateField k Ω) : Prop :=
  ∀ S : Finset Ω, (↑S : Set Ω) ⊆ K' → ∀ η : ℝ≥0, 1 < η → ∃ D : Derivation k K' Ω,
    (∀ x : K', (x : Ω) ∈ pPowField p l → D x = 0) ∧ (∀ x : K', (x : Ω) = a → D x = 1) ∧
    ∀ x : K', (x : Ω) ∈ S → w (D x) * δ ≤ η * w (x : Ω)

omit [Desingularization.PerfectBaseField k] [CharP Ω p] in
lemma exists_taylor_representations_val_le_mul_val (hA4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (K : IntermediateField k Ω) (z : Ω) (hz : z ∉ K)
    (hzp : z ^ p ∈ K) (S : Finset Ω) (hS : (↑S : Set Ω) ⊆ (K⟮z⟯).restrictScalars k)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ (h : K) (Pf : Ω → K[X]), ∀ s ∈ S, (Pf s).natDegree < p ∧ aeval z (Pf s) = s ∧
      ∀ j, w (((taylor h (Pf s)).coeff j : Ω) * (z - h) ^ j) ≤ η * w s := by
  classical
  have hrep : ∀ s ∈ S, ∃ P : K[X], P.natDegree < p ∧ aeval z P = s :=
    fun s hs => exists_polynomial_natDegree_lt_aeval_eq K z hz hzp s (hS hs)
  choose! Pf hPf using hrep
  obtain ⟨h, hh⟩ := exists_val_taylor_coeff_term_le_mul_val_aeval w hA4 K z hz hzp (S.image Pf)
    (by intro P hP; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hP; exact (hPf s hs).1) η hη
  refine ⟨h, Pf, fun s hs => ⟨(hPf s hs).1, (hPf s hs).2, fun j => ?_⟩⟩
  have := hh (Pf s) (Finset.mem_image_of_mem _ hs) j
  rwa [(hPf s hs).2] at this

lemma hasSmallDerivation_adjoin_pPowField (hA4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (ha : a ∈ l) (hδ0 : 0 < δ)
    (hδ : ∀ c ∈ l, δ ≤ w (a - c ^ p)) :
    HasSmallDerivation w l a δ ((pPowField p l)⟮a⟯.restrictScalars k) := by
  have hnot : a ∉ pPowField p l := by
    rintro ⟨c, hc, hca⟩
    have := hδ c hc
    rw [hca, sub_self, map_zero] at this
    exact absurd hδ0 (not_lt.2 this)
  have hap : a ^ p ∈ pPowField p l := ⟨a, ha, rfl⟩
  intro S hS η hη
  obtain ⟨h, Pf, hPf⟩ := exists_taylor_representations_val_le_mul_val w hA4 (pPowField p l) a hnot hap S hS η hη
  obtain ⟨D', hag, haz⟩ :=
    exists_derivation_extension_adjoin (pPowField p l) (0 : Derivation k (pPowField p l) Ω) a 1 hnot hap (by simp)
  refine ⟨D', fun x hx => by rw [hag x hx]; rfl, haz, fun x hx => ?_⟩
  obtain ⟨hdeg, hev, hb⟩ := hPf x hx
  have hR : δ ≤ w (a - h) := by
    obtain ⟨c, hc, hch⟩ := h.2
    rw [← hch]; exact hδ c hc
  have hu : D' ⟨a - h, sub_mem (mem_adjoin_simple_restrictScalars_self _ a) (mem_adjoin_simple_restrictScalars_of_mem _ a _ h.2)⟩ = 1 := by
    have : (⟨a - h, sub_mem (mem_adjoin_simple_restrictScalars_self _ a) (mem_adjoin_simple_restrictScalars_of_mem _ a _ h.2)⟩ : (pPowField p l)⟮a⟯.restrictScalars k) =
        ⟨a, mem_adjoin_simple_restrictScalars_self _ a⟩ - ⟨h, mem_adjoin_simple_restrictScalars_of_mem _ a _ h.2⟩ := rfl
    rw [this, map_sub, haz _ rfl, hag _ h.2]; simp
  rw [derivation_apply_eq_sum_taylor_coeff (pPowField p l) a D' h (Pf x) p hdeg x hev.symm, hu, ← le_div_iff₀ hδ0]
  apply Valuation.map_sum_le
  intro j _
  rw [hag _ ((taylor h (Pf x)).coeff j).2, le_div_iff₀ hδ0]
  rcases j with _ | i
  · simp
  · have hbi := hb (i + 1)
    have hn := val_natCast_le_one w (i + 1)
    set c : Ω := ((taylor h (Pf x)).coeff (i + 1) : Ω)
    have e : c * (((i + 1 : ℕ) : Ω) * (a - h) ^ (i + 1 - 1) * 1) + (a - h) ^ (i + 1) *
        (0 : Derivation k (pPowField p l) Ω) ((taylor h (Pf x)).coeff (i + 1)) =
        c * (((i + 1 : ℕ) : Ω) * (a - h) ^ i) := by simp
    rw [e]
    calc w (c * (((i + 1 : ℕ) : Ω) * (a - h) ^ i)) * δ
        = w c * w ((i + 1 : ℕ) : Ω) * w (a - h) ^ i * δ := by
          simp only [map_mul, map_pow]; ring
      _ ≤ w c * 1 * w (a - h) ^ i * w (a - h) := by gcongr
      _ = w (c * (a - h) ^ (i + 1)) := by rw [map_mul, map_pow]; ring
      _ ≤ η * w x := hbi

lemma hasSmallDerivation_adjoin_simple (hA4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (K : IntermediateField k Ω) (hG : HasSmallDerivation w l a δ K)
    (hlp : pPowField p l ≤ K) (haK : a ∈ K) (z : Ω) (hz : z ∉ K) (hzl : z ∈ l) (hδ0 : 0 < δ) :
    HasSmallDerivation w l a δ ((K⟮z⟯).restrictScalars k) := by
  classical
  have hzp : z ^ p ∈ K := hlp ⟨z, hzl, rfl⟩
  intro S hS η hη
  set η₁ : ℝ≥0 := η ^ ((2 : ℕ) : ℝ)⁻¹ with hη₁
  have h1 : 1 < η₁ := NNReal.one_lt_rpow hη (by positivity)
  have hη₁2 : η₁ ^ 2 = η := NNReal.rpow_inv_natCast_pow η (by norm_num)
  obtain ⟨h, Pf, hPf⟩ := exists_taylor_representations_val_le_mul_val w hA4 K z hz hzp S hS η₁ h1
  set S' : Finset Ω := S.biUnion fun s =>
    (Finset.range p).image fun j => ((taylor h (Pf s)).coeff j : Ω) with hS'
  have hS'K : (↑S' : Set Ω) ⊆ K := by
    intro y hy
    obtain ⟨s, _, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact ((taylor h (Pf s)).coeff j).2
  obtain ⟨D, hDl, hDa, hDb⟩ := hG S' hS'K η₁ h1
  obtain ⟨D', hag, haz⟩ := exists_derivation_extension_adjoin K D z (D h) hz hzp (hDl _ ⟨z, hzl, rfl⟩)
  refine ⟨D', fun x hx => by rw [hag x (hlp hx)]; exact hDl _ hx,
    fun x hx => by rw [hag x (by rw [hx]; exact haK)]; exact hDa _ hx, fun x hx => ?_⟩
  obtain ⟨hdeg, hev, hb⟩ := hPf x hx
  have hu : D' ⟨z - h, sub_mem (mem_adjoin_simple_restrictScalars_self _ z) (mem_adjoin_simple_restrictScalars_of_mem _ z _ h.2)⟩ = 0 := by
    have : (⟨z - h, sub_mem (mem_adjoin_simple_restrictScalars_self _ z) (mem_adjoin_simple_restrictScalars_of_mem _ z _ h.2)⟩ : (K⟮z⟯).restrictScalars k) =
        ⟨z, mem_adjoin_simple_restrictScalars_self _ z⟩ - ⟨h, mem_adjoin_simple_restrictScalars_of_mem _ z _ h.2⟩ := rfl
    rw [this, map_sub, haz _ rfl, hag _ h.2]; simp
  rw [derivation_apply_eq_sum_taylor_coeff K z D' h (Pf x) p hdeg x hev.symm, hu, ← le_div_iff₀ hδ0]
  apply Valuation.map_sum_le
  intro j hj
  rw [hag _ ((taylor h (Pf x)).coeff j).2, le_div_iff₀ hδ0, mul_zero, mul_zero, zero_add]
  have hmem : (((taylor h (Pf x)).coeff j : K) : Ω) ∈ S' :=
    Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
  have hd := hDb ((taylor h (Pf x)).coeff j) hmem
  have hbj := hb j
  calc w ((z - h) ^ j * D ⟨_, ((taylor h (Pf x)).coeff j).2⟩) * δ
      = w (z - h) ^ j * (w (D ((taylor h (Pf x)).coeff j)) * δ) := by
        rw [map_mul, map_pow]; ring
    _ ≤ w (z - h) ^ j * (η₁ * w ((taylor h (Pf x)).coeff j : Ω)) := by gcongr
    _ = η₁ * w (((taylor h (Pf x)).coeff j : Ω) * (z - h) ^ j) := by
        rw [map_mul, map_pow]; ring
    _ ≤ η₁ * (η₁ * w (x : Ω)) := by gcongr
    _ = η * w (x : Ω) := by rw [← hη₁2]; ring

theorem exists_hasSmallDerivation_intermediateField (hA4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (ha : a ∈ l) (hδ0 : 0 < δ)
    (hδ : ∀ c ∈ l, δ ≤ w (a - c ^ p)) (T : Finset Ω) (hT : (↑T : Set Ω) ⊆ l) :
    ∃ K : IntermediateField k Ω, pPowField p l ≤ K ∧ K ≤ l ∧ a ∈ K ∧ (↑T : Set Ω) ⊆ K ∧
      HasSmallDerivation w l a δ K := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hnot : a ∉ pPowField p l := by
      rintro ⟨c, hc, hca⟩
      have := hδ c hc
      rw [hca, sub_self, map_zero] at this
      exact absurd hδ0 (not_lt.2 this)
    refine ⟨(pPowField p l)⟮a⟯.restrictScalars k, fun x hx => mem_adjoin_simple_restrictScalars_of_mem _ a x hx,
      adjoin_simple_restrictScalars_le (pPowField p l) l a hnot ⟨a, ha, rfl⟩ (pPowField_le l) ha, mem_adjoin_simple_restrictScalars_self _ a, by simp,
      hasSmallDerivation_adjoin_pPowField w l a δ hA4 ha hδ0 hδ⟩
  | insert z T hzT ih =>
    have hzl : z ∈ l := hT (by simp)
    obtain ⟨K, hlp, hKl, haK, hTK, hG⟩ := ih (fun y hy => hT (by simp [hy]))
    by_cases hz : z ∈ K
    · refine ⟨K, hlp, hKl, haK, ?_, hG⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hz
      · exact hTK hy
    · refine ⟨(K⟮z⟯).restrictScalars k, fun x hx => mem_adjoin_simple_restrictScalars_of_mem _ z x (hlp hx),
        adjoin_simple_restrictScalars_le K l z hz (hlp ⟨z, hzl, rfl⟩) hKl hzl, mem_adjoin_simple_restrictScalars_of_mem _ z a haK, ?_,
        hasSmallDerivation_adjoin_simple w l a δ hA4 K hG hlp haK z hz hzl hδ0⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact mem_adjoin_simple_restrictScalars_self _ y
      · exact mem_adjoin_simple_restrictScalars_of_mem _ z y (hTK hy)

end Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension
