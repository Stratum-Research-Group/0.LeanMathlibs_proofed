import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.IntegralUnitSandwich
universe u

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.exists_integral_unit_sandwich {k A B K L : Type u} [Field k] [CommRing A] [IsDomain A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra k K] [Algebra B L] {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a))
    (hk : ∀ c : k, ∃ a : A, algebraMap k K c = algebraMap A K a)
    (J : ι → Ideal A) (hJ : ∀ i, (J i).map b₁ = (J i).map b₂) (g g' : ι → A) (hg : ∀ i, g i ∈ J i)
    (hg' : ∀ i, g' i ∈ J i) (hg0 : ∀ i, algebraMap A K (g i) ≠ 0) (hg0' : ∀ i, algebraMap A K (g' i) ≠ 0)
    (S : Set K) (hS : S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g) (Of O O' : Subalgebra k K)
    (hRSO : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g ⊆ (O : Set K)) (hRSO' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ⊆ (O' : Set K))
    (hOfO : ∀ x ∈ Of, x ∈ O) (hInt : ∀ x ∈ Of, IsIntegral (Algebra.adjoin A S) x) (φ : K) (hφ : φ ∈ Of)
    (hφ0 : φ ≠ 0) (hOeq : O = Algebra.adjoin k ((Of : Set K) ∪ {φ⁻¹}))
    (l l' : Fin r → K) (iδ iα : Fin r → ι)
    (hl : ∀ D, l D = algebraMap A K (g (iδ D)) / algebraMap A K (g (iα D)))
    (hl' : ∀ D, l' D = algebraMap A K (g' (iδ D)) / algebraMap A K (g' (iα D)))
    (T : Subalgebra B L) (hT₁ : ∀ x ∈ O, φ₁ x ∈ T) (hT₂ : ∀ x ∈ O', φ₂ x ∈ T) :
    ∃ e : L, e ≠ 0 ∧ IsIntegral (Algebra.adjoin B (φ₂ '' (O' : Set K))) e ∧ e ∈ T ∧ e⁻¹ ∈ T ∧
      (∀ x ∈ O, IsIntegral (Algebra.adjoin B ((Algebra.adjoin B (φ₂ '' (O' : Set K)) : Set L) ∪ {e⁻¹})) (φ₁ x)) ∧
      ∀ D, φ₁ (l D) / φ₂ (l' D) ∈ Algebra.adjoin B (φ₁ '' (O : Set K) ∪ φ₂ '' (O' : Set K)) ∧
        φ₂ (l' D) / φ₁ (l D) ∈ Algebra.adjoin B (φ₁ '' (O : Set K) ∪ φ₂ '' (O' : Set K)) := by
  classical
  have hJs : ∀ i, (J i).map b₂ = (J i).map b₁ := fun i => (hJ i).symm
  have hS₂T : Algebra.adjoin B (φ₂ '' (O' : Set K)) ≤ T := Algebra.adjoin_le (fun _ ⟨x, hx, e⟩ => e ▸ hT₂ x hx)
  have hS₁T : Algebra.adjoin B (φ₁ '' (O : Set K)) ≤ T := Algebra.adjoin_le (fun _ ⟨x, hx, e⟩ => e ▸ hT₁ x hx)
  have he₀S₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g' ∈ Algebra.adjoin B (φ₂ '' (O' : Set K)) :=
    Algebra.adjoin_mono (Set.image_mono (f := φ₂) hRSO') (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_mem_adjoin b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g g' hg)
  have he₀inv : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹ ∈ Algebra.adjoin B (φ₁ '' (O : Set K)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_inv]
    exact Algebra.adjoin_mono (Set.image_mono (f := φ₁) hRSO) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_mem_adjoin b₂ b₁ φ₂ φ₁ h₂ h₁ J hJs g' g hg')
  have he₀ne : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g' ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_ne_zero φ₁ φ₂ g g' hg0 hg0'
  set e₀ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g' with he₀def
  set S₂ := Algebra.adjoin B (φ₂ '' (O' : Set K)) with hS₂
  set T₀ := Algebra.adjoin B ((S₂ : Set L) ∪ {e₀⁻¹}) with hT₀
  have hT₀' : Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ∪ {e₀⁻¹}) ≤ T₀ :=
    Algebra.adjoin_le (Set.union_subset (fun _ ⟨x, hx, e⟩ => Algebra.subset_adjoin (Or.inl (e ▸
      Algebra.subset_adjoin ⟨x, hRSO' hx, rfl⟩))) (fun _ hz => Algebra.subset_adjoin (Or.inr hz)))
  have hmap : ∀ z ∈ Algebra.adjoin A S, φ₁ z ∈ T₀ := by
    intro z hz
    refine Algebra.adjoin_induction (hx := hz) (fun z hz => ?_) (fun a => ?_) (fun x y _ _ hx hy => ?_)
      (fun x y _ _ hx hy => ?_)
    · exact hT₀' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.map_mem_adjoin_of_mem_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g g' hg hg0 hg0' (hS hz))
    · rw [h₁]; exact T₀.algebraMap_mem _
    · rw [map_add]; exact T₀.add_mem hx hy
    · rw [map_mul]; exact T₀.mul_mem hx hy
  have hOfInt : ∀ x ∈ Of, IsIntegral T₀ (φ₁ x) := fun x hx =>
    IsIntegral.map_of_comp_eq (φ₁.restrict (Algebra.adjoin A S) T₀ hmap) φ₁ (by ext; rfl) (hInt x hx)
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.exists_pow_mul_isIntegral_of_adjoin_inv S₂ he₀S₂ he₀ne (hOfInt φ hφ)
  have hφ1 : φ₁ φ ≠ 0 := (map_ne_zero φ₁).mpr hφ0
  have hφO : φ ∈ O := hOfO φ hφ
  have hφiO : φ⁻¹ ∈ O := by rw [hOeq]; exact Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨e₀ ^ (N + 1) * φ₁ φ, mul_ne_zero (pow_ne_zero _ he₀ne) hφ1, ?_, ?_, ?_, ?_, ?_⟩
  · have e : e₀ ^ (N + 1) * φ₁ φ = e₀ * (e₀ ^ N * φ₁ φ) := by ring
    rw [e]
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem S₂ he₀S₂).mul hN
  · exact T.mul_mem (T.pow_mem (hS₂T he₀S₂) _) (hT₁ φ hφO)
  · have e : (e₀ ^ (N + 1) * φ₁ φ)⁻¹ = (e₀⁻¹) ^ (N + 1) * φ₁ φ⁻¹ := by rw [mul_inv, inv_pow, map_inv₀]
    rw [e]
    exact T.mul_mem (T.pow_mem (hS₁T he₀inv) _) (hT₁ _ hφiO)
  · set S₂e := Algebra.adjoin B ((S₂ : Set L) ∪ {(e₀ ^ (N + 1) * φ₁ φ)⁻¹}) with hS₂e
    have hS₂S₂e : S₂ ≤ S₂e := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have heinv : (e₀ ^ (N + 1) * φ₁ φ)⁻¹ ∈ S₂e := Algebra.subset_adjoin (Or.inr rfl)
    have hT₀int : ∀ y ∈ T₀, IsIntegral S₂e y := by
      intro y hy
      refine Algebra.adjoin_induction (hx := hy) (fun z hz => ?_) (fun b => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (S₂e.algebraMap_mem b))
        (fun x y _ _ hx hy => hx.add hy) (fun x y _ _ hx hy => hx.mul hy)
      rcases hz with hz | hz
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (hS₂S₂e hz)
      · rw [Set.mem_singleton_iff.mp hz]
        have e : e₀⁻¹ = (e₀ ^ N * φ₁ φ) * (e₀ ^ (N + 1) * φ₁ φ)⁻¹ := by
          rw [mul_inv, pow_succ, mul_inv]
          field_simp
        rw [e]
        exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_le hS₂S₂e hN).mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ heinv)
    intro x hx
    rw [hOeq] at hx
    refine Algebra.adjoin_induction (hx := hx) (fun z hz => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
      (fun x y _ _ hx hy => ?_)
    · rcases hz with hz | hz
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_trans_of_isIntegral S₂e T₀ hT₀int (hOfInt z hz)
      · rw [Set.mem_singleton_iff.mp hz, map_inv₀]
        have e : (φ₁ φ)⁻¹ = e₀ ^ (N + 1) * (e₀ ^ (N + 1) * φ₁ φ)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ he₀ne), one_mul]
        rw [e]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (S₂e.mul_mem (S₂e.pow_mem (hS₂S₂e he₀S₂) _) heinv)
    · obtain ⟨a, ha⟩ := hk c
      rw [ha, h₁]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (S₂e.algebraMap_mem _)
    · rw [map_add]; exact hx.add hy
    · rw [map_mul]; exact hx.mul hy
  · intro D
    set U := Algebra.adjoin B (φ₁ '' (O : Set K) ∪ φ₂ '' (O' : Set K)) with hU
    have hU₁ : Algebra.adjoin B (φ₁ '' (O : Set K)) ≤ U := Algebra.adjoin_mono Set.subset_union_left
    have hU₂ : S₂ ≤ U := Algebra.adjoin_mono Set.subset_union_right
    have f1 : φ₁ (algebraMap A K (g (iδ D))) / φ₂ (algebraMap A K (g' (iδ D))) ∈ U :=
      hU₂ (Algebra.adjoin_mono (Set.image_mono (f := φ₂) hRSO')
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g' (iδ D) (hg (iδ D))))
    have f2 : φ₂ (algebraMap A K (g' (iα D))) / φ₁ (algebraMap A K (g (iα D))) ∈ U :=
      hU₁ (Algebra.adjoin_mono (Set.image_mono (f := φ₁) hRSO)
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₂ b₁ φ₂ φ₁ h₂ h₁ J hJs g (iα D) (hg' (iα D))))
    have f3 : φ₂ (algebraMap A K (g' (iδ D))) / φ₁ (algebraMap A K (g (iδ D))) ∈ U :=
      hU₁ (Algebra.adjoin_mono (Set.image_mono (f := φ₁) hRSO)
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₂ b₁ φ₂ φ₁ h₂ h₁ J hJs g (iδ D) (hg' (iδ D))))
    have f4 : φ₁ (algebraMap A K (g (iα D))) / φ₂ (algebraMap A K (g' (iα D))) ∈ U :=
      hU₂ (Algebra.adjoin_mono (Set.image_mono (f := φ₂) hRSO')
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g' (iα D) (hg (iα D))))
    have n1 := (map_ne_zero φ₁).mpr (hg0 (iα D))
    have n2 := (map_ne_zero φ₂).mpr (hg0' (iα D))
    have n3 := (map_ne_zero φ₁).mpr (hg0 (iδ D))
    have n4 := (map_ne_zero φ₂).mpr (hg0' (iδ D))
    rw [hl D, hl' D, map_div₀, map_div₀]
    constructor
    · have e : φ₁ (algebraMap A K (g (iδ D))) / φ₁ (algebraMap A K (g (iα D))) /
          (φ₂ (algebraMap A K (g' (iδ D))) / φ₂ (algebraMap A K (g' (iα D)))) =
          (φ₁ (algebraMap A K (g (iδ D))) / φ₂ (algebraMap A K (g' (iδ D)))) *
            (φ₂ (algebraMap A K (g' (iα D))) / φ₁ (algebraMap A K (g (iα D)))) := by
        field_simp
      rw [e]; exact U.mul_mem f1 f2
    · have e : φ₂ (algebraMap A K (g' (iδ D))) / φ₂ (algebraMap A K (g' (iα D))) /
          (φ₁ (algebraMap A K (g (iδ D))) / φ₁ (algebraMap A K (g (iα D)))) =
          (φ₂ (algebraMap A K (g' (iδ D))) / φ₁ (algebraMap A K (g (iδ D)))) *
            (φ₁ (algebraMap A K (g (iα D))) / φ₂ (algebraMap A K (g' (iα D)))) := by
        field_simp
      rw [e]; exact U.mul_mem f3 f4

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.IntegralUnitSandwich
