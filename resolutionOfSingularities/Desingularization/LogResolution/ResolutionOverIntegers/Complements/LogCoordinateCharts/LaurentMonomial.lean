import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorResidueCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {n : ℕ} (G : TorusGrading k L n)

theorem pow_mem_piece {x : L} {l : Fin n → ℤ} (hx : x ∈ G.pc l) : ∀ m : ℕ, x ^ m ∈ G.pc ((m : ℤ) • l)
  | 0 => by simpa using G.one
  | m + 1 => by
    rw [pow_succ]
    have := G.mul _ _ _ _ (pow_mem_piece hx m) hx
    convert this using 2
    push_cast; rw [add_smul, one_smul]

theorem zpow_mem_piece {x : L} {l : Fin n → ℤ} (hx : x ∈ G.pc l) (m : ℤ) : x ^ m ∈ G.pc (m • l) := by
  cases m with
  | ofNat m => simpa using pow_mem_piece G hx m
  | negSucc m =>
    rw [zpow_negSucc]
    have := G.inv _ _ (pow_mem_piece G hx (m + 1))
    convert this using 2
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl

def laurentMonomial (t : Fin n → L) (m : Fin n → ℤ) : L := ∏ i, t i ^ m i

theorem laurentMonomial_mem_piece {t : Fin n → L} (ht : ∀ i, t i ∈ G.pc (Pi.single i 1)) (m : Fin n → ℤ) : laurentMonomial t m ∈ G.pc m := by
  classical
  have key : ∀ s : Finset (Fin n), ∏ i ∈ s, t i ^ m i ∈ G.pc (∑ i ∈ s, m i • Pi.single i (1 : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using G.one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (zpow_mem_piece G (ht a) _) ih
  have e : (∑ i, m i • Pi.single i (1 : ℤ) : Fin n → ℤ) = m := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  have := key Finset.univ
  rw [e] at this; exact this

theorem laurentMonomial_add {t : Fin n → L} (ht0 : ∀ i, t i ≠ 0) (m m' : Fin n → ℤ) :
    laurentMonomial t (m + m') = laurentMonomial t m * laurentMonomial t m' := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (ht0 _), Finset.prod_mul_distrib]

theorem laurentMonomial_zero (t : Fin n → L) : laurentMonomial t 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_single (t : Fin n → L) (i : Fin n) (c : ℤ) : laurentMonomial t (Pi.single i c) = t i ^ c := by
  classical
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

def mulMonomialSubmodule (B₀ : Subalgebra k L) (t : Fin n → L) (m : Fin n → ℤ) : Submodule k L :=
  (Subalgebra.toSubmodule B₀).map (LinearMap.mulRight k (laurentMonomial t m))

theorem mem_mulMonomialSubmodule {B₀ : Subalgebra k L} {t : Fin n → L} {m : Fin n → ℤ} {z : L} :
    z ∈ mulMonomialSubmodule B₀ t m ↔ ∃ b ∈ B₀, b * laurentMonomial t m = z := by
  simp [mulMonomialSubmodule]

theorem mulMonomialSubmodule_le_piece {B₀ : Subalgebra k L} {t : Fin n → L} (hB : ∀ b ∈ B₀, b ∈ G.pc 0)
    (ht : ∀ i, t i ∈ G.pc (Pi.single i 1)) (m : Fin n → ℤ) : mulMonomialSubmodule B₀ t m ≤ G.pc m := by
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_mulMonomialSubmodule.1 hz
  simpa using G.mul _ _ _ _ (hB b hb) (laurentMonomial_mem_piece G ht m)

variable {B₀ : Subalgebra k L} {t : Fin n → L}

theorem mul_mem_mulMonomialSubmodule (ht0 : ∀ i, t i ≠ 0) {m m' : Fin n → ℤ} {x y : L} (hx : x ∈ mulMonomialSubmodule B₀ t m) (hy : y ∈ mulMonomialSubmodule B₀ t m') :
    x * y ∈ mulMonomialSubmodule B₀ t (m + m') := by
  obtain ⟨b, hb, rfl⟩ := mem_mulMonomialSubmodule.1 hx
  obtain ⟨c, hc, rfl⟩ := mem_mulMonomialSubmodule.1 hy
  refine mem_mulMonomialSubmodule.2 ⟨b * c, B₀.mul_mem hb hc, ?_⟩
  rw [laurentMonomial_add ht0]; ring

theorem mul_mem_iSup_mulMonomialSubmodule (ht0 : ∀ i, t i ≠ 0) {x y : L} (hx : x ∈ ⨆ m, mulMonomialSubmodule B₀ t m) (hy : y ∈ ⨆ m, mulMonomialSubmodule B₀ t m) :
    x * y ∈ ⨆ m, mulMonomialSubmodule B₀ t m := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ m, mulMonomialSubmodule B₀ t m) hx (fun m x hx => ?_)
    (by simp) (fun x₁ x₂ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
  exact Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ m, mulMonomialSubmodule B₀ t m) hy
    (fun m' y hy => Submodule.mem_iSup_of_mem _ (mul_mem_mulMonomialSubmodule ht0 hx hy)) (by simp)
    (fun y₁ y₂ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)

theorem mem_iSup_mulMonomialSubmodule_of_mem_adjoin (ht0 : ∀ i, t i ≠ 0) {x : L}
    (hx : x ∈ Algebra.adjoin k ((B₀ : Set L) ∪ Set.range t ∪ Set.range (fun i => (t i)⁻¹))) :
    x ∈ ⨆ m, mulMonomialSubmodule B₀ t m := by
  have h0 : ∀ b ∈ B₀, b ∈ ⨆ m, mulMonomialSubmodule B₀ t m := fun b hb =>
    Submodule.mem_iSup_of_mem 0 (mem_mulMonomialSubmodule.2 ⟨b, hb, by rw [laurentMonomial_zero, mul_one]⟩)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact h0 x hx
    · exact Submodule.mem_iSup_of_mem (Pi.single i 1)
        (mem_mulMonomialSubmodule.2 ⟨1, B₀.one_mem, by rw [laurentMonomial_single, one_mul, zpow_one]⟩)
    · exact Submodule.mem_iSup_of_mem (Pi.single i (-1))
        (mem_mulMonomialSubmodule.2 ⟨1, B₀.one_mem, by rw [laurentMonomial_single, one_mul, zpow_neg_one]⟩)
  | algebraMap c => exact h0 _ (B₀.algebraMap_mem c)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_iSup_mulMonomialSubmodule ht0 hx hy

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {n : ℕ}

theorem exists_finsupp_sum_eq_of_mem_iSup (Q : (Fin n → ℤ) → Submodule k L) {x : L} (hx : x ∈ ⨆ m, Q m) :
    ∃ f : (Fin n → ℤ) →₀ L, (∀ m, f m ∈ Q m) ∧ f.sum (fun _ x => x) = x := by
  classical
  refine Submodule.iSup_induction _
    (motive := fun x => ∃ f : (Fin n → ℤ) →₀ L, (∀ m, f m ∈ Q m) ∧ f.sum (fun _ x => x) = x) hx
    (fun m x hx => ?_) ⟨0, fun _ => Submodule.zero_mem _, by simp⟩ (fun x y hx hy => ?_)
  · refine ⟨Finsupp.single m x, fun m' => ?_, by simp⟩
    by_cases h : m = m'
    · subst h; simpa using hx
    · rw [Finsupp.single_apply, if_neg h]; exact Submodule.zero_mem _
  · obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨f + g, fun m => ?_, ?_⟩
    · rw [Finsupp.add_apply]; exact Submodule.add_mem _ (hf m) (hg m)
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

variable (G : TorusGrading k L n)

theorem exists_decomposition_mul_mem_of_mul_eq (Q : (Fin n → ℤ) → Submodule k L) (hQ : ∀ m, Q m ≤ G.pc m) {w : L} {l : Fin n → ℤ}
    (hw : w ∈ G.pc l) {a b : L} (ha : a ∈ ⨆ m, Q m) (hb : b ∈ ⨆ m, Q m) (hab : w * b = a) :
    ∃ f : (Fin n → ℤ) →₀ L, (∀ m, f m ∈ Q m) ∧ f.sum (fun _ x => x) = b ∧ ∀ m, w * f m ∈ Q (m + l) := by
  classical
  obtain ⟨f, hf, hfb⟩ := exists_finsupp_sum_eq_of_mem_iSup Q hb
  obtain ⟨g, hg, hga⟩ := exists_finsupp_sum_eq_of_mem_iSup Q ha
  refine ⟨f, hf, hfb, fun m => ?_⟩
  by_cases hm : m ∈ f.support
  · have key := HomogeneousDecomposition.eq_apply_add_of_sum_eq_sum G l (s := f.support) (c := fun m => w * f m)
      (fun m _ => by rw [add_comm]; exact G.mul _ _ _ _ hw (hQ m (hf m))) g (fun d => hQ d (hg d))
      (by rw [← Finset.mul_sum, hga, ← hab, ← hfb]; rfl)
    rw [key m hm]; exact hg _
  · rw [Finsupp.notMem_support_iff.1 hm, mul_zero]; exact Submodule.zero_mem _

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
