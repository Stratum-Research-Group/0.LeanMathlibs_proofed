import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {M : ℕ} {κ : Type u} [CommRing κ]

def IsOfLevel (r : ℕ) (n : Matrix (Fin M) (Fin M) κ) : Prop := ∀ a l : Fin M, (a : ℕ) < l + r → n a l = 0

lemma zero_isOfLevel (r : ℕ) : IsOfLevel r (0 : Matrix (Fin M) (Fin M) κ) := fun _ _ _ => rfl

lemma IsOfLevel.add {r : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) (hy : IsOfLevel r y) :
    IsOfLevel r (x + y) := fun a l h => by simp [hx a l h, hy a l h]

lemma IsOfLevel.neg {r : ℕ} {x : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) : IsOfLevel r (-x) :=
  fun a l h => by simp [hx a l h]

lemma IsOfLevel.sub {r : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) (hy : IsOfLevel r y) :
    IsOfLevel r (x - y) := fun a l h => by simp [hx a l h, hy a l h]

lemma IsOfLevel.smul {r : ℕ} (c : κ) {x : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) : IsOfLevel r (c • x) :=
  fun a l h => by simp [hx a l h]

lemma IsOfLevel.of_le {r s : ℕ} (hrs : r ≤ s) {x : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel s x) : IsOfLevel r x :=
  fun a l h => hx a l (by omega)

lemma IsOfLevel.mul {r s : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) (hy : IsOfLevel s y) :
    IsOfLevel (r + s) (x * y) := by
  intro a l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (a : ℕ) < j + r
  · simp [hx a j hj]
  · simp [hy j l (by omega)]

lemma IsOfLevel.pow {r : ℕ} {x : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) (n : ℕ) (hn : 1 ≤ n) :
    IsOfLevel (n * r) (x ^ n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hx
    · rw [pow_succ, Nat.succ_mul]; exact (ih hk).mul hx

lemma IsOfLevel.eq_zero_of_le {r : ℕ} (hr : M ≤ r) {x : Matrix (Fin M) (Fin M) κ} (hx : IsOfLevel r x) : x = 0 := by
  ext a l; exact hx a l (by omega)

lemma isOfLevel_zero_of_isUnitriangular {g : Matrix (Fin M) (Fin M) κ} (hg : IsUnitriangular g) : IsOfLevel 0 g := fun a l h => hg.2 a l (Fin.lt_def.mpr (by omega))

lemma isOfLevel_one_sub_one_of_isUnitriangular {g : Matrix (Fin M) (Fin M) κ} (hg : IsUnitriangular g) : IsOfLevel 1 (g - 1) := by
  intro a l h
  rcases Nat.lt_or_ge (a : ℕ) l with h' | h'
  · have : a < l := h'
    simp [hg.2 a l this, Matrix.one_apply_ne (ne_of_lt this)]
  · have : a = l := Fin.ext (by omega)
    subst this; simp [hg.1 a]

lemma one_isOfLevel_zero : IsOfLevel 0 (1 : Matrix (Fin M) (Fin M) κ) := by
  intro a l h
  have : a ≠ l := fun e => by subst e; omega
  simp [Matrix.one_apply_ne this]

end

section

lemma finite_of_finite_fibers {G β : Type*} [Group G] {S K : Set G} {F : Set β} (φ : G → β) (hK : K.Finite)
    (hF : F.Finite) (hφ : ∀ x ∈ S, φ x ∈ F) (hfib : ∀ x ∈ S, ∀ x' ∈ S, φ x = φ x' → x⁻¹ * x' ∈ K) :
    S.Finite := by
  classical
  let c : β → G := fun b => if h : ∃ x ∈ S, φ x = b then h.choose else 1
  refine (hF.biUnion fun b _ => hK.image (fun k => c b * k)).subset ?_
  intro x hx
  have hex : ∃ y ∈ S, φ y = φ x := ⟨x, hx, rfl⟩
  have hc : c (φ x) = hex.choose := dif_pos hex
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine Set.mem_biUnion (hφ x hx) ⟨(c (φ x))⁻¹ * x, ?_, by simp⟩
  rw [hc]; exact hfib _ h1 _ hx h2

lemma infinite_centralizer_inter {G : Type*} [Group G] (A : Subgroup G) (hA : (A : Set G).Infinite) (F : Set G)
    (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F) (T : Finset G)
    (hT : ∀ t ∈ T, t ∈ A) : {x | x ∈ A ∧ ∀ t ∈ T, x * t = t * x}.Infinite := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hA
  | insert y T hy ih =>
    have hyA : y ∈ A := hT y (Finset.mem_insert_self _ _)
    have ih' := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    intro hfin
    apply ih'
    refine finite_of_finite_fibers (fun x => x * y * x⁻¹ * y⁻¹) hfin hF (fun x hx => hc x hx.1 y hyA) ?_
    intro x hx x' hx' e
    refine ⟨A.mul_mem (A.inv_mem hx.1) hx'.1, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h2 : x * t * x⁻¹ = x' * t * x'⁻¹ := mul_right_cancel e
      calc x⁻¹ * x' * t = x⁻¹ * (x' * t * x'⁻¹) * x' := by group
        _ = x⁻¹ * (x * t * x⁻¹) * x' := by rw [h2]
        _ = t * (x⁻¹ * x') := by group
    · have c1 : Commute x t := hx.2 t ht
      have c2 : Commute x' t := hx'.2 t ht
      exact (c1.inv_left.mul_left c2).eq

lemma exists_infinite_commuting_subset {G : Type*} [Group G] (A : Subgroup G) (hA : (A : Set G).Infinite) (F : Set G)
    (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F) :
    ∃ T : Set G, T ⊆ A ∧ T.Infinite ∧ ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := by
  classical
  let S : Set (Set G) := {T | T ⊆ A ∧ ∀ x ∈ T, ∀ y ∈ T, x * y = y * x}
  have hch : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hcS hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy
    obtain ⟨s1, hs1, hx1⟩ := hx
    obtain ⟨s2, hs2, hy2⟩ := hy
    rcases hchain.total hs1 hs2 with h | h
    · exact (hcS hs2).2 x (h hx1) y hy2
    · exact (hcS hs1).2 x hx1 y (h hy2)
  obtain ⟨m, -, hmax⟩ := zorn_subset_nonempty S hch ∅ ⟨Set.empty_subset _, by simp⟩
  refine ⟨m, hmax.1.1, ?_, hmax.1.2⟩
  intro hfin
  obtain ⟨x, hx, hxT⟩ := (infinite_centralizer_inter A hA F hF hc hfin.toFinset
    (fun t ht => hmax.1.1 (hfin.mem_toFinset.mp ht))).exists_notMem_finset hfin.toFinset
  have hins : insert x m ∈ S := by
    refine ⟨Set.insert_subset hx.1 hmax.1.1, ?_⟩
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact hx.2 b (hfin.mem_toFinset.mpr hb)
    · exact (hx.2 a (hfin.mem_toFinset.mpr ha)).symm
    · exact hmax.1.2 a ha b hb
  have := hmax.2 hins (Set.subset_insert _ _)
  exact hxT (hfin.mem_toFinset.mpr (this (Set.mem_insert _ _)))

lemma exists_infinite_elementary_abelian {G : Type*} [Group G] (p : ℕ) (A : Subgroup G) (hA : (A : Set G).Infinite)
    (F : Set G) (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F)
    (hp : ∀ x ∈ A, x ^ p ∈ F) :
    ∃ E : Set G, E ⊆ A ∧ E.Infinite ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x ^ p = 1 := by
  obtain ⟨T, hTA, hTinf, hTc⟩ := exists_infinite_commuting_subset A hA F hF hc
  let B := Subgroup.closure T
  have hBA : B ≤ A := (Subgroup.closure_le A).mpr hTA
  have h1 : B ≤ Subgroup.centralizer T := (Subgroup.closure_le _).mpr fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => hTc y hy x hx
  have h2 : B ≤ Subgroup.centralizer (B : Set G) := (Subgroup.closure_le _).mpr fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  have hBc : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := fun x hx y hy =>
    (Subgroup.mem_centralizer_iff.mp (h2 hy) x hx)
  refine ⟨{x | x ∈ B ∧ x ^ p = 1}, fun x hx => hBA hx.1, ?_, fun x hx y hy => hBc x hx.1 y hy.1,
    fun x hx => hx.2⟩
  intro hfin
  apply hTinf
  refine (finite_of_finite_fibers (S := (B : Set G)) (fun x => x ^ p) hfin hF (fun x hx => hp x (hBA hx)) ?_).subset
    Subgroup.subset_closure
  intro x hx x' hx' e
  refine ⟨B.mul_mem (B.inv_mem hx) hx', ?_⟩
  have hcm : Commute x⁻¹ x' := hBc _ (B.inv_mem hx) _ hx'
  rw [hcm.mul_pow, inv_pow, e, inv_mul_cancel]

end

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
