import Desingularization.LogResolution.StableChartRefinement.ChartRingValuationNorm
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

def IsSeenByPoints (j : 𝒜.ι) (ψ : K) : Prop := ∃ h : ψ ∈ 𝒜.R j, ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ψ, h⟩‖₊ = v ψ

def LetterExtends {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (i j : 𝒜.ι) (ν : K) : Prop :=
  ∃ h : ν ∈ 𝒜.R j, (∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ν, h⟩‖₊ = v ν) ∧ ∃ T, IsLetterExtension 𝒜 ℓ i j ⟨ν, h⟩ T

variable {F 𝒜}

theorem isSeenByPoints_mono {j j' : 𝒜.ι} (h : 𝒜.le j j') {ψ : K} (hs : IsSeenByPoints F 𝒜 j ψ) : IsSeenByPoints F 𝒜 j' ψ := by
  obtain ⟨hψ, hn⟩ := hs
  exact ⟨𝒜.le_R j j' h hψ, fun π hπ => hn _ (PointExtension.comp_inclusion_mem_centredPoints 𝒜 h hπ)⟩

theorem exists_ne_zero_valuation_lt_one_of_dense (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b) :
    ∃ r : K, r ≠ 0 ∧ v r < 1 := by
  obtain ⟨r, h1, h2⟩ := hden 0 1 zero_lt_one le_rfl
  exact ⟨r, fun h => by simp [h] at h1, h2⟩

variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_letterExtends_unitDescendsToChart (hE : LetterExtendsUpTower.{u}) (hL : HasIsometricGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    {Λ : Type} [DecidableEq Λ] {eΛ : Λ → ℕ} (ℓ : ∀ a, ParametrizedPointMap k v F (eΛ a)) (hℓ : ∀ a, (ℓ a).gr = 𝒜.gr)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (sG : ∀ a, Fin (eΛ a) → F)
    (hG : ∀ a, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) (sG a)) (i : 𝒜.ι) (X : Finset K) (hX0 : ∀ x ∈ X, x ≠ 0)
    (r : ℝ≥0) (hr : r < 1) (hXr : ∀ x ∈ X, v x ≤ r) (S : Finset Λ) :
    ∃ (ν : Λ → K) (j₀ : 𝒜.ι), 𝒜.le i j₀ ∧ (∀ a ∈ S, r < v (ν a) ∧ v (ν a) < 1) ∧
      ∀ j, 𝒜.le j₀ j → ∀ a ∈ S, LetterExtends F 𝒜 (ℓ a) i j (ν a) ∧
        (∀ x ∈ X, UnitDescendsToChart 𝒜.gr (ℓ a) (𝒜.R j) x (ν a)) ∧ ∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν a) := by
  classical
  have hr0 := exists_ne_zero_valuation_lt_one_of_dense hden
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, i, 𝒜.le_refl i, by simp, fun j _ a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a S ha IH =>
    obtain ⟨ν, j₀, hij₀, hν, hall⟩ := IH
    obtain ⟨ρa, hρa, hExt⟩ := hE k K v F 𝒜 (eΛ a) (ℓ a) (hℓ a) hL hr0 j₀
    have hd : ∀ x ∈ X, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
        ∀ (R : Subring K), R ≤ v.integer → 𝒜.gr.toSubring ≤ R → (↑S : Set K) ⊆ R → UnitDescendsToChart 𝒜.gr (ℓ a) R x ν :=
      fun x hx => hℓ a ▸ exists_unitDescendsToChart (ℓ a) x (hX0 x hx) P₀ hP₀ (sG a) (hG a) hr0
    choose! ρx hρx hdx using hd
    have hm : max (max r ρa) (X.sup ρx) < 1 :=
      max_lt (max_lt hr hρa) ((Finset.sup_lt_iff (by simp)).2 fun x hx => hρx x hx)
    obtain ⟨νa, hνa1, hνa2⟩ := hden _ 1 hm le_rfl
    have hrν : r < v νa := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hνa1
    have hρaν : ρa < v νa := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hνa1
    have hxν : ∀ x ∈ X, ρx x < v νa := fun x hx =>
      lt_of_le_of_lt ((Finset.le_sup (f := ρx) hx).trans (le_max_right _ _)) hνa1
    obtain ⟨j₀', hj₀', hE'⟩ := hExt νa hρaν hνa2.le
    have hS : ∀ x ∈ X, ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
        ∀ (R : Subring K), R ≤ v.integer → 𝒜.gr.toSubring ≤ R → (↑S : Set K) ⊆ R → UnitDescendsToChart 𝒜.gr (ℓ a) R x νa :=
      fun x hx => hdx x hx νa (hxν x hx) hνa2.le
    choose! Sx hSx1 hSx2 using hS
    have hνa0 : 0 < v νa := lt_of_le_of_lt r.2 hrν
    have hΨ : ∀ ψ ∈ X.biUnion Sx ∪ X.image (fun x => x / νa), v ψ ≤ 1 := by
      intro ψ hψ
      rcases Finset.mem_union.1 hψ with h | h
      · obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.1 h
        exact hSx1 x hx ψ hψx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        rw [map_div₀, div_le_one₀ hνa0]
        exact (hXr x hx).trans hrν.le
    obtain ⟨j₁, hj₁, hseen⟩ := exists_le_chartRing_nnnorm_eq_valuation (F := F) 𝒜 j₀' _ hΨ
    refine ⟨Function.update ν a νa, j₁, 𝒜.le_trans i j₀ j₁ hij₀ (𝒜.le_trans j₀ j₀' j₁ hj₀' hj₁), ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]; exact ⟨hrν, hνa2⟩
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Function.update_of_ne hba]; exact hν b hb
    · intro j hj b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]
        obtain ⟨hνj, hn, T, hT⟩ := hE' j (𝒜.le_trans j₀' j₁ j hj₁ hj)
        refine ⟨⟨hνj, hn, _, isLetterExtension_comp_inclusion 𝒜 (ℓ b) hij₀ hT⟩, fun x hx => ?_, fun x hx => ?_⟩
        · refine hSx2 x hx (𝒜.R j) (𝒜.R_le j) (groundField_le_chartRing 𝒜 j) fun y hy => ?_
          obtain ⟨hy', -⟩ := hseen y (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, hy⟩))
          exact 𝒜.le_R j₁ j hj hy'
        · exact isSeenByPoints_mono hj (hseen _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Function.update_of_ne hba]
        exact hall j (𝒜.le_trans j₀ j₁ j (𝒜.le_trans j₀ j₀' j₁ hj₀' hj₁) hj) b hb

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
