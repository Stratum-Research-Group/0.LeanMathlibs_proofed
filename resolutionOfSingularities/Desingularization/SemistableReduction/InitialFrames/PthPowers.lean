import Desingularization.SemistableReduction.OrthonormalFrames.TateDecompositionOfFiniteReduction
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.PthPowerIndependence

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def pthPowers (p : ℕ) [Fact p.Prime] [CharP E p] (L : Subfield E) : Subfield E :=
  L.map (@frobenius E _ p (ExpChar.prime Fact.out))

lemma mem_pthPowers_iff {L : Subfield E} {x : E} : x ∈ pthPowers p L ↔ ∃ l ∈ L, l ^ p = x := by
  simp [pthPowers, Subfield.mem_map, frobenius_def]

lemma pow_mem_pthPowers {L : Subfield E} {l : E} (hl : l ∈ L) : l ^ p ∈ pthPowers p L := mem_pthPowers_iff.2 ⟨l, hl, rfl⟩

lemma mul_pow_mem_span_pthPowers {L : Subfield E} {ι : Type*} [Fintype ι] (e : ι → E) (t : E) {g : E}
    (hg : g ∈ Submodule.span L (Set.range e)) :
    t * g ^ p ∈ Submodule.span (pthPowers p L) (Set.range fun k => t * e k ^ p) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hg
  have key : t * (∑ i, c i • e i) ^ p =
      ∑ i, (⟨(c i : E) ^ p, pow_mem_pthPowers (c i).2⟩ : pthPowers p L) • (t * e i ^ p) := by
    simp only [Subfield.smul_def, smul_eq_mul]
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]; ring
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma linearIndependent_pthPowers_mul_mul {L : Subfield E} {α ι : Type*} [Fintype α] [Fintype ι] (M : α → E) (hM : ∀ a, M a ∈ L)
    (hMi : ∀ ρ : α → E, (∀ a, ρ a ∈ L) → ∑ a, M a * ρ a ^ p = 0 → ∀ a, ρ a = 0)
    (e : ι → E) (he : LinearIndependent L e) (t : E) (ht : t ≠ 0) :
    LinearIndependent (pthPowers p L) fun x : α × ι => t * (M x.1 * e x.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  choose lam hlam hlamE using fun y => (mem_pthPowers_iff (p := p)).1 (g y).2
  simp only [Subfield.smul_def, ← hlamE, smul_eq_mul] at hg
  have hsum : t * ∑ k, (∑ a, M a * lam (a, k) ^ p) * e k =
      ∑ y : α × ι, lam y ^ p * (t * (M y.1 * e y.2)) := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hg] at hsum
  have h1 : ∑ k, (∑ a, M a * lam (a, k) ^ p) * e k = 0 :=
    (mul_eq_zero.1 hsum).resolve_left ht
  have hmem : ∀ k, ∑ a, M a * lam (a, k) ^ p ∈ L := fun k =>
    L.sum_mem fun a _ => L.mul_mem (hM a) (L.pow_mem (hlam _) p)
  have h2 := (Fintype.linearIndependent_iff.1 he) (fun k => ⟨_, hmem k⟩)
    (by simpa [Subfield.smul_def] using h1) x.2
  have h3 : ∑ a, M a * lam (a, x.2) ^ p = 0 := by simpa using congrArg Subtype.val h2
  have h4 := hMi (fun a => lam (a, x.2)) (fun a => hlam _) h3 x.1
  apply Subtype.ext
  simp only [ZeroMemClass.coe_zero]
  rw [← hlamE x]
  simp [h4, hp.out.ne_zero]

lemma not_forall_mem_span_of_linearIndependent_prod {K : Subfield E} {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] (α0 : α)
    [Nonempty ι] (v : α × ι → E) (hv : LinearIndependent K v) (N : {β // β ≠ α0} × ι → E)
    (hs : ∀ x, v x ∈ Submodule.span K (Set.range N)) : False := by
  classical
  have h1 := linearIndependent_le_span' v hv (Set.range N) (by rintro _ ⟨x, rfl⟩; exact hs x)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h1
  have h2 : Fintype.card (Set.range N) ≤ Fintype.card ({β // β ≠ α0} × ι) := by
    convert Fintype.card_range_le N
  have h3 : Fintype.card {β // β ≠ α0} < Fintype.card α :=
    Fintype.card_subtype_lt (p := fun β => β ≠ α0) (x := α0) (by simp)
  have h4 : Fintype.card ({β // β ≠ α0} × ι) < Fintype.card (α × ι) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_lt_mul_of_pos_right h3 Fintype.card_pos
  omega

end

end Desingularization.SemistableReduction.AffinoidFrames.PthPowerIndependence
