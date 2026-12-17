import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
universe u

section

open Polynomial

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le {N N' : Submodule A K} (h : N ≤ N') : ∀ i : ℕ, N ^ i ≤ N' ^ i
  | 0 => le_rfl
  | i + 1 => by rw [pow_succ, pow_succ]; exact mul_le_mul' (pow_le_pow_of_le h i) h

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_mono {N N' : Submodule A K} (h : N ≤ N') {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N' x := by
  obtain ⟨n, a, ha, he⟩ := hx
  exact ⟨n, a, fun i => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.pow_le_pow_of_le h i (ha i), he⟩

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece (E F : Submodule A K) (ν : ℕ × ℕ) : Submodule A K := E ^ ν.1 * F ^ ν.2

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_pow (E F : Submodule A K) (k : ℕ) (ν : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F ν ^ k = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F (k • ν) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← pow_mul, mul_comm]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_mul (E F : Submodule A K) (α β : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F β = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F (α + β) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece, Prod.fst_add, Prod.snd_add, pow_add]; ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mul_mem_bigradedPiece {E F : Submodule A K} {α β : ℕ × ℕ} {x y : K} (hx : x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F α) (hy : y ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F β) :
    x * y ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F (α + β) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_mul E F α β ▸ Submodule.mul_mem_mul hx hy

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra (E F : Submodule A K) : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) where
  carrier := {G | ∀ ν, G.coeff ν ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F ν}
  mul_mem' {G H} hG hH ν := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · rw [← h]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mul_mem_bigradedPiece (hG _) (hH _)
    · exact Submodule.zero_mem _
  add_mem' {G H} hG hH ν := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hG ν) (hH ν)
  algebraMap_mem' c ν := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one]
      exact Submodule.algebraMap_mem c
    · exact Submodule.zero_mem _

open AddMonoidAlgebra in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isIntegral_single_of_integralOverSubmodule {E F : Submodule A K} {ν : ℕ × ℕ} {x : K}
    (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F ν) x) : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) (single ν x) := by
  obtain ⟨n, a, ha, he⟩ := h
  have hb : ∀ i, single ((i + 1) • ν) (a (i + 1)) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F := by
    intro i μ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_pow E F (i + 1) ν ▸ ha (i + 1)
    · exact Submodule.zero_mem _
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (⟨_, hb i⟩ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · have hterm : ∀ i ∈ Finset.range (n + 1),
        eval₂ (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) (AddMonoidAlgebra K (ℕ × ℕ))) (single ν x)
          (C (⟨_, hb i⟩ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) * X ^ (n - i)) =
        single ((n + 1) • ν) (a (i + 1) * x ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, single_pow]
      change single _ _ * single _ _ = _
      rw [single_mul_single, ← add_smul, show i + 1 + (n - i) = n + 1 by omega]
    rw [eval₂_add, eval₂_finsetSum, Finset.sum_congr rfl hterm, eval₂_X_pow, single_pow]
    have hs : ∀ (m : ℕ × ℕ) (g : ℕ → K) (s : Finset ℕ), ∑ i ∈ s, single m (g i) = single m (∑ i ∈ s, g i) :=
      fun m g s => (map_sum (singleAddHom m) g s).symm
    rw [hs, ← single_add, he, single_zero]

open AddMonoidAlgebra in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_isIntegral_single {E F : Submodule A K} {ν : ℕ × ℕ} {x : K}
    (h : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) (single ν x)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F ν) x := by
  classical
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : ℕ → ℕ × ℕ → K, (∀ k μ, f k μ ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F μ) ∧
      ∀ k μ, f k μ = ((p.coeff k : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) : AddMonoidAlgebra K (ℕ × ℕ)).coeff μ :=
    ⟨_, fun k μ => (p.coeff k).2 μ, fun _ _ => rfl⟩
  have E' : x ^ n + ∑ k ∈ Finset.range n, f k ((n - k) • ν) * x ^ k = 0 := by
    rw [hp.as_sum, hn] at he
    have := congrArg (fun G : AddMonoidAlgebra K (ℕ × ℕ) => G.coeff (n • ν)) he
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, single_pow] at this
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hf2, coeff_mul_single_eq_coeff_mul ((n - k) • ν)]
    · rfl
    · intro m _
      have e : (n - k) • ν + k • ν = n • ν := by rw [← add_smul, Nat.sub_add_cancel hk.le]
      exact ⟨fun h => add_right_cancel (h.trans e.symm), fun h => h ▸ e⟩
  refine ⟨n, fun j => if j ≤ n then f (n - j) (j • ν) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_pow]; exact hf1 _ _
    · exact Submodule.zero_mem _
  · have E'' := congrArg (x * ·) E'
    simp only [mul_add, Finset.mul_sum, mul_zero] at E''
    dsimp only
    rw [Finset.sum_range_succ, if_neg (by omega), zero_mul, add_zero]
    rw [← Finset.sum_range_reflect] at E''
    rw [← E'', pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega), show n - (i + 1) = n - 1 - i by omega, show n - (n - 1 - i) = i + 1 by omega,
      show n - i = n - 1 - i + 1 by omega, pow_succ']
    ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_iff_isIntegral_single {E F : Submodule A K} {ν : ℕ × ℕ} {x : K} :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece E F ν) x ↔ IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra E F) (AddMonoidAlgebra.single ν x) :=
  ⟨_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isIntegral_single_of_integralOverSubmodule, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_isIntegral_single⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_rees (𝔈 : Submodule A K) (IS : Ideal A) (ν : ℕ × ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece 𝔈 (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ν = 𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2 := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece, mul_pow, pow_add]; ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal_le_one (IS : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS ≤ 1 := by
  rw [Submodule.one_eq_range]; exact LinearMap.map_le_range

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

open AddMonoidAlgebra in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData (𝔈 : Submodule A K) (IS : Ideal A) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K where
  piece ν :=
    { carrier := {x | IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra 𝔈 (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (single ν x)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, single_add] at *; exact hx.add hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, single_zero]; exact isIntegral_zero
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [← smul_single, Algebra.smul_def, IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra 𝔈 (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))]
        exact isIntegral_algebraMap.mul hx }
  one_mem_piece := by
    change IsIntegral _ (single 0 (1 : K))
    rw [← one_def]; exact isIntegral_one
  mul_mem_piece ν ν' x y hx hy := by
    change IsIntegral _ (single (ν + ν') (x * y))
    rw [← single_mul_single]; exact IsIntegral.mul hx hy
  piece_step n n' x hx := by
    change IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra 𝔈 (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (single (n, n' + 1) x) at hx
    change IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedReesAlgebra 𝔈 (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (single (n + 1, n') x)
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_iff_isIntegral_single, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_rees] at *
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_mono ?_ hx
    dsimp only
    rw [show n + (n' + 1) = n + 1 + n' by omega, pow_succ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS), ← mul_assoc]
    calc 𝔈 ^ (n + 1 + n') * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ n' * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 ^ (n + 1 + n') * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ n' * 1 :=
          mul_le_mul' le_rfl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal_le_one IS)
      _ = _ := mul_one _
  baseIdeal := IS

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData_isNormalized (𝔈 : Submodule A K) (IS : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData 𝔈 IS) 𝔈 IS := by
  refine ⟨rfl, fun ν => ?_⟩
  ext x
  change IsIntegral _ _ ↔ _
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_iff_isIntegral_single, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.bigradedPiece_rees]
  rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (ν : ℕ × ℕ) (x : K) :
    x ∈ Q.piece ν ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2) x := by
  rw [← SetLike.mem_coe, hQ.2 ν]; rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_normalized : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataExistence.{u} :=
  fun _ _ _ _ _ 𝔈 IS => ⟨_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData 𝔈 IS, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData_isNormalized 𝔈 IS⟩

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
