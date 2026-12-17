import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType

universe u

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_finite_of_finiteType_range (A : Type u) [CommRing A] [CharP A p]
    (h : Algebra.FiniteType (frobenius A p).range A) : (frobenius A p).Finite := by
  have : Algebra.IsIntegral (frobenius A p).range A := by
    constructor
    intro x
    refine IsIntegral.of_pow (n := p) hp.out.pos ?_
    have hx : x ^ p ∈ (frobenius A p).range := ⟨x, by simp [frobenius_def]⟩
    have : x ^ p = algebraMap (frobenius A p).range A ⟨x ^ p, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hfin : Module.Finite (frobenius A p).range A := Algebra.IsIntegral.finite
  have h1 : (algebraMap (frobenius A p).range A).Finite := RingHom.finite_algebraMap.mpr hfin
  have h2 : (frobenius A p).rangeRestrict.Finite :=
    RingHom.Finite.of_surjective _ (frobenius A p).rangeRestrict_surjective
  have := h1.comp h2
  convert this using 1
  ext x; rfl

theorem exists_finset_forall_mem_span_frobenius_range (k : Type u) [Field k] [CharP k p] (hk : (frobenius k p).Finite) :
    ∃ β : Finset k, ∀ c : k, c ∈ Submodule.span (frobenius k p).range (β : Set k) := by
  have hk' : ((algebraMap (frobenius k p).range k).comp (frobenius k p).rangeRestrict).Finite := by
    convert hk using 1
    ext x; rfl
  have h1 := RingHom.Finite.of_comp_finite hk'
  rw [RingHom.finite_algebraMap] at h1
  obtain ⟨β, hβ⟩ := h1.fg_top
  exact ⟨β, fun c => hβ ▸ Submodule.mem_top⟩

theorem frobenius_finite_of_essFiniteType (k A : Type u) [Field k] [CommRing A] [Algebra k A] [CharP k p] [CharP A p]
    [hA : Algebra.EssFiniteType k A] (hk : (frobenius k p).Finite) : (frobenius A p).Finite := by
  classical
  obtain ⟨β, hβ⟩ := exists_finset_forall_mem_span_frobenius_range k hk
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).mp hA
  apply frobenius_finite_of_finiteType_range
  set T := Algebra.adjoin (frobenius A p).range ((σ ∪ β.image (algebraMap k A) : Finset A) : Set A) with hT
  have hpow : ∀ y : A, y ^ p ∈ T := fun y => by
    have hx : y ^ p ∈ (frobenius A p).range := ⟨y, by simp [frobenius_def]⟩
    have : y ^ p = algebraMap (frobenius A p).range A ⟨y ^ p, hx⟩ := rfl
    rw [this]; exact T.algebraMap_mem _
  have hk1 : ∀ c : k, algebraMap k A c ∈ T := by
    intro c
    induction hβ c using Submodule.span_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul r x _ hx =>
      obtain ⟨d, hd⟩ := r.2
      have : algebraMap k A (r • x) = (algebraMap k A d) ^ p * algebraMap k A x := by
        show algebraMap k A ((r : k) * x) = _
        rw [map_mul, ← hd, frobenius_def, map_pow]
      rw [this]
      exact T.mul_mem (hpow _) hx
  have hadj : ∀ y ∈ Algebra.adjoin k (σ : Set A), y ∈ T := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp [hx])
    | algebraMap c => exact hk1 c
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  refine ⟨⟨σ ∪ β.image (algebraMap k A), ?_⟩⟩
  rw [← hT, eq_top_iff]
  intro x _
  obtain ⟨t, ht, htu, hxt⟩ := hσ x
  obtain ⟨u, rfl⟩ := htu
  have : x = (x * u) * (u : A) ^ (p - 1) * ((u⁻¹ : Aˣ) : A) ^ p := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
    have hu0 : ∀ q : ℕ, u ^ q * u⁻¹ ^ (q + 1) = u⁻¹ := fun q => by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul]
    have hu : u ^ (p - 1) * u⁻¹ ^ p = u⁻¹ := by
      have := hu0 (p - 1)
      rwa [← hp1] at this
    have hu' : (u : A) ^ (p - 1) * ((u⁻¹ : Aˣ) : A) ^ p = ((u⁻¹ : Aˣ) : A) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu]
    rw [mul_assoc (x * u), hu', mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact T.mul_mem (T.mul_mem (hadj _ hxt) (T.pow_mem (hadj _ ht) _)) (hpow _)
end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_pos_forall_lt_mem_pow_of_isPBasis {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t)
    (M : Ideal R) (v : R → ℝ≥0) (c : ℝ≥0) (hc : 0 < c)
    (hth : ∀ (a : (ι → Fin p) → R) (I : ι → Fin p), c * v (a I) ^ p ≤ v (∑ J, pMonomial p t J * a J ^ p))
    (h1 : ∀ a, v a < 1 → a ∈ M) : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a, v a < ε → a ∈ M ^ (p ^ k)
  | 0 => ⟨1, one_pos, fun a ha => by simpa using h1 a ha⟩
  | k + 1 => by
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_lt_mem_pow_of_isPBasis t ht M v c hc hth h1 k
    refine ⟨c * ε ^ p, mul_pos hc (pow_pos hε _), fun a ha => ?_⟩
    obtain ⟨b, hb, -⟩ := ht a
    have hbI : ∀ I, b I ∈ M ^ (p ^ k) := fun I => h _ (by
      have h2 := hth b I
      rw [← hb] at h2
      have h3 : v (b I) ^ p < ε ^ p := lt_of_mul_lt_mul_left (h2.trans_lt ha) (by positivity)
      exact lt_of_pow_lt_pow_left₀ p (by positivity) h3)
    rw [hb]
    refine Ideal.sum_mem _ fun I _ => Ideal.mul_mem_left _ _ ?_
    rw [pow_succ, pow_mul]
    exact Ideal.pow_mem_pow (hbI I) p

theorem smallValuationMemPowOfRegularModel_of_residueLift (hK2 : IsPBasisRegularParamsAppendResidueLift.{u} p) (hFP : HasUniquePDegreeOfFrobeniusFinite.{u} p) : SmallValuationMemPowOfRegularModel.{u} p := by
  intro Ω _ _ _ w _ κ L hκ _ hthick R m z hreg N
  obtain ⟨hrl, hess, hfrac, hdom, hmax, hspan, hdim⟩ := hreg
  have := hrl
  have := hess
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  have hfrobR : (frobenius R p).Finite := frobenius_finite_of_essFiniteType κ R hκ
  have : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap κ (ResidueField R)).injective p
  have hfrobQ : (frobenius (ResidueField R) p).Finite := by
    have h1 : ((residue R).comp (frobenius R p)).Finite :=
      (RingHom.Finite.of_surjective _ residue_surjective).comp hfrobR
    have h2 : (residue R).comp (frobenius R p) = (frobenius (ResidueField R) p).comp (residue R) := by
      ext x; simp [frobenius_def]
    rw [h2] at h1
    exact RingHom.Finite.of_comp_finite h1
  obtain ⟨⟨e, Wb, hWb⟩, -⟩ := hFP (ResidueField R) hfrobQ
  choose W hW using fun i => residue_surjective (R := R) (Wb i)
  have hWc : residue R ∘ W = Wb := funext hW
  have ht : IsPBasis p (Fin.append z W) := hK2 R hrl hfrobR m e z W hspan hdim (hWc ▸ hWb)
  set t := Fin.append z W with ht_def
  set eq := Fintype.equivFin (Fin (m + e) → Fin p) with heq
  set n := Fintype.card (Fin (m + e) → Fin p)
  let b : Fin n → L := fun j => ((pMonomial p t (eq.symm j) : R) : L)
  have hsum : ∀ a : (Fin (m + e) → Fin p) → R,
      ∑ j, b j * ((a (eq.symm j) : R) : L) ^ p = ((∑ I, pMonomial p t I * a I ^ p : R) : L) := by
    intro a
    have h1 : ((∑ I, pMonomial p t I * a I ^ p : R) : L) = ∑ I, ((pMonomial p t I : R) : L) * ((a I : R) : L) ^ p := by
      push_cast; rfl
    rw [h1, ← Equiv.sum_comp eq.symm]
  have hind : Desingularization.LogResolution.ThickLocalUniformization.IsPIndependent p b := by
    intro a ha
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ a
    choose r hr using fun j => hd j (Finset.mem_univ j)
    have h0 : ∑ I, pMonomial p t I * r (eq I) ^ p = 0 := by
      apply IsFractionRing.injective R L
      rw [map_zero]
      have : ((∑ I, pMonomial p t I * r (eq I) ^ p : R) : L) = (d : L) ^ p * ∑ j, b j * a j ^ p := by
        rw [← hsum (fun I => r (eq I))]
        simp only [Equiv.apply_symm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := hr j
        simp only [Algebra.smul_def] at this
        change ((r j : R) : L) = _ at this
        rw [this, show algebraMap R L (d : R) = ((d : R) : L) from rfl]
        ring
      exact this.trans (by rw [ha, mul_zero])
    obtain ⟨_, -, huniq⟩ := ht 0
    have hr0 : (fun I => r (eq I)) = fun _ => 0 := by
      have e1 := huniq (fun I => r (eq I)) h0.symm
      have e2 := huniq (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
      rw [e1, e2]
    intro j
    have hrj : r j = 0 := by simpa using congr_fun hr0 (eq.symm j)
    have := hr j
    rw [hrj, map_zero, Algebra.smul_def] at this
    have hd0 : algebraMap R L (d : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    exact (mul_eq_zero.mp this.symm).resolve_left hd0
  obtain ⟨c, hc, hcb⟩ := hthick n b hind
  have hth : ∀ (a : (Fin (m + e) → Fin p) → R) (I : Fin (m + e) → Fin p),
      c * w (((a I : R) : L) : Ω) ^ p ≤ w ((((∑ J, pMonomial p t J * a J ^ p : R)) : L) : Ω) := by
    intro a I
    have h1 := hcb (fun j => ((a (eq.symm j) : R) : L)) (eq I)
    simp only [Equiv.symm_apply_apply] at h1
    rw [hsum a] at h1
    exact h1
  have h1 : ∀ a : R, w ((a : L) : Ω) < 1 → a ∈ maximalIdeal R := fun a ha => (hmax a).2 ha
  obtain ⟨ε, hε, hεN⟩ := exists_pos_forall_lt_mem_pow_of_isPBasis t ht (maximalIdeal R) (fun a => w ((a : L) : Ω)) c hc hth h1 N
  refine ⟨ε, hε, fun a ha => ?_⟩
  rw [hspan]
  exact Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (hεN a ha)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType
