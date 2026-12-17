import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CompatibleResolution
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.restrictInt_apply (B : Finset ℕ) (l : ℕ → ℤ) (j : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B l j = if j ∈ B then l j else 0 := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.face_face (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {B B' : Finset ℕ} (h : B' ⊆ B) : (c.face B).face B' = c.face B' := by
  show (⟨B', (c.lattice.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B')⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) = ⟨B', c.lattice.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B')⟩
  congr 1
  rw [AddSubgroup.map_map]
  congr 1
  ext l j
  simp only [AddMonoidHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.restrictInt_apply]
  by_cases hj : j ∈ B'
  · simp [hj, h hj]
  · simp [hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.face_support_self (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (hc : c.IsAdmissible) : c.face c.support = c := by
  obtain ⟨A, Λ⟩ := c
  show (⟨A, Λ.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict A)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) = ⟨A, Λ⟩
  have key : ∀ l ∈ Λ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict A l = l := by
    intro l hl; funext j; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.restrictInt_apply]; split_ifs with hj
    · rfl
    · exact (hc.1 l hl j hj).symm
  congr 1
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [key y hy]; exact hy
  · intro hx; exact ⟨x, hx, key x hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.isUnimodularPiecewiseLinear_congr {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g g' : (ℕ → ℚ) → ℚ} (h : ∀ t ∈ c.positiveOrthant, g t = g' t) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c g' := by
  obtain ⟨h0, F, hF, hmin, hdom⟩ := hg
  refine ⟨fun t ht => by rw [← h t ht]; exact h0 t ht, F, hF, fun t ht => by rw [← h t ht]; exact hmin t ht,
    fun l hl => ?_⟩
  obtain ⟨R, hR, hRd⟩ := hdom l hl
  refine ⟨R, hR, ?_⟩
  rw [← hRd]
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, e⟩; exact ⟨ht, (h t ht).trans e⟩
  · rintro ⟨ht, e⟩; exact ⟨ht, (h t ht).symm.trans e⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCompatibleResolution (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : Prop :=
  (∀ B ⊆ c.support, ∀ t, (∀ j ∉ B, t j = 0) → ψ (c.face B) t = ψ c t) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c (ψ c)

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank (L : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (n : ℕ) (G ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ :=
  fun c t => if c ∈ L ∧ c.support.card = n then
      (if ∀ j ∈ c.support, t j ≠ 0 then G c t else ψ (c.face (c.support.filter (fun j => t j ≠ 0))) t)
    else ψ c t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.exists_compatible_resolution_succ (L : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (hOK : ∀ c ∈ L, c.IsAdmissible) (hface : ∀ c ∈ L, ∀ B ⊆ c.support, c.face B ∈ L)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.InteriorUnimodularRefinement) (n : ℕ) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ)
    (hψ : ∀ c ∈ L, c.support.card < n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCompatibleResolution ψ c) : ∃ ψ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ, ∀ c ∈ L, c.support.card < n + 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCompatibleResolution ψ' c := by
  classical
  have hex : ∀ c ∈ L, c.support.card = n → ∃ g' : (ℕ → ℚ) → ℚ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c g' ∧
      ∀ B ⊂ c.support, ∀ t ∈ c.positiveOrthant, (∀ j ∉ B, t j = 0) → g' t = ψ (c.face B) t := by
    intro c hc hn
    have hlt : ∀ B ⊂ c.support, (c.face B).support.card < n := fun B hB => hn ▸ Finset.card_lt_card hB
    obtain ⟨g, hg, hgb⟩ := hT c (hOK c hc) ψ (fun B hB => (hψ _ (hface c hc B hB.1) (hlt B hB)).2)
      (fun B hB B' hB' t _ hsupp => by
        have := (hψ _ (hface c hc B hB.1) (hlt B hB)).1 B' hB' t hsupp
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.face_face c hB'] at this
        exact this.symm)
    obtain ⟨g', hg', hg'b⟩ := hI c (hOK c hc) g hg
    refine ⟨g', hg', fun B hB t ht hsupp => ?_⟩
    obtain ⟨j, hjA, hjB⟩ := Finset.exists_of_ssubset hB
    rw [hg'b t ht ⟨j, hjA, hsupp j hjB⟩, hgb B hB t ht hsupp]
  choose! G hG hGb using hex
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank L n G ψ, fun c hc hcn => ?_⟩
  have hsmall : ∀ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone, d.support.card < n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank L n G ψ d = ψ d := by
    intro d hd; funext t; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank]; rw [if_neg (fun h => by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hcn with hlt | heq
  · have hc' := hψ c hc hlt
    refine ⟨fun B hB t ht => ?_, ?_⟩
    · have hB' : (c.face B).support.card < n := lt_of_le_of_lt (Finset.card_le_card hB) hlt
      rw [hsmall _ hB', hsmall _ hlt]; exact hc'.1 B hB t ht
    · rw [hsmall _ hlt]; exact hc'.2
  · have hbd : ∀ t : ℕ → ℚ, ¬ (∀ j ∈ c.support, t j ≠ 0) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank L n G ψ c t = ψ (c.face (c.support.filter (fun j => t j ≠ 0))) t := by
      intro t ht; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank]; rw [if_pos ⟨hc, heq⟩, if_neg ht]
    have hsub : ∀ t : ℕ → ℚ, (∀ j ∉ c.support, t j = 0) → ∀ j ∉ c.support.filter (fun j => t j ≠ 0), t j = 0 := by
      intro t ht j hj
      by_cases hjA : j ∈ c.support
      · by_contra hne; exact hj (Finset.mem_filter.mpr ⟨hjA, hne⟩)
      · exact ht j hjA
    refine ⟨fun B hB t ht => ?_, ?_⟩
    · rcases eq_or_ssubset_of_subset hB with hBA | hBA
      · rw [hBA, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.face_support_self c (hOK c hc)]
      · have hB' : (c.face B).support.card < n := heq ▸ Finset.card_lt_card hBA
        obtain ⟨j, hjA, hjB⟩ := Finset.exists_of_ssubset hBA
        rw [hsmall _ hB', hbd t (fun h => h j hjA (ht j hjB))]
        have hB0 : c.support.filter (fun j => t j ≠ 0) ⊆ B := by
          intro i hi; rw [Finset.mem_filter] at hi; by_contra hiB; exact hi.2 (ht i hiB)
        have := (hψ _ (hface c hc B hB) hB').1 _ hB0 t
          (hsub t (fun i hi => ht i (fun h => hi (hB h))))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.face_face c hB0] at this
        exact this.symm
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.isUnimodularPiecewiseLinear_congr (g := G c) (fun t ht => ?_) (hG c hc heq)
      by_cases hall : ∀ j ∈ c.support, t j ≠ 0
      · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.extendOnRank]; rw [if_pos ⟨hc, heq⟩, if_pos hall]
      · rw [hbd t hall]
        push Not at hall
        obtain ⟨j, hjA, hj0⟩ := hall
        refine (hGb c hc heq _ ?_ t ht (hsub t ht.1))
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j ∈ c.support.filter (fun j => t j ≠ 0) := by rw [h]; exact hjA
        exact (Finset.mem_filter.mp this).2 hj0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.local_resolution_of_tent_and_refinement (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.InteriorUnimodularRefinement) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists := by
  intro L hL hOK hface
  have P : ∀ n, ∃ ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ, ∀ c ∈ L, c.support.card < n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCompatibleResolution ψ c := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ => 0, fun c _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨ψ, hψ⟩ := ih
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.exists_compatible_resolution_succ L hOK hface hT hI n ψ hψ
  obtain ⟨N, hN⟩ : ∃ N, ∀ c ∈ L, c.support.card < N := by
    obtain ⟨N, hN⟩ := (hL.image (fun c => c.support.card)).bddAbove
    exact ⟨N + 1, fun c hc => Nat.lt_succ_of_le (hN ⟨c, hc, rfl⟩)⟩
  obtain ⟨ψ, hψ⟩ := P N
  exact ⟨ψ, fun c hc => hψ c hc (hN c hc)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CompatibleResolution
