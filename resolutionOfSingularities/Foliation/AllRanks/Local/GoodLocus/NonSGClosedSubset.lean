import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodSpreads

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Local

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem not_isStronglyGood_of_partial_witness [IsNoetherianRing O] {TT : Submodule O (Derivation k O O)}
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) {s c : ℕ} {X : Fin s → Derivation k O O} (hX : IsSingularDerivationBasis TT X)
    {g : Fin c → O} (hg : ∀ i, IsInvariantCotangentElt TT (g i))
    {a : Fin s → Fin c → Fin c → O} (ha : ∀ j i, X j (g i) - ∑ l, a j i l * g l ∈ maximalIdeal O ^ 2)
    (hcov : ∀ j h, IsInvariantCotangentElt TT h → ∃ b : Fin c → O, X j h - ∑ i, b i * g i ∈ maximalIdeal O ^ 2)
    (cv : Fin s → AlgebraicClosure (ResidueField O)) (hcv : cv ≠ 0)
    (hnil : IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))))) :
    ¬ IsStronglyGood TT := by
  classical
  intro hSG
  obtain ⟨c', f, hf⟩ := exists_isInvariantCotangentBasis TT
  choose a' ha' using fun j i => hf.2.1 _ (isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinv (hX.1 j) (hf.1 i))
  choose P hP using fun i => hf.2.1 _ (hg i)
  choose R hR using fun j m => hcov j (f m) (hf.1 m)
  let ψ : O →+* AlgebraicClosure (ResidueField O) := (algebraMap (ResidueField O) _).comp (residue O)
  let Pm : Matrix (Fin c) (Fin c') O := Matrix.of P
  let Rm : Fin s → Matrix (Fin c') (Fin c) O := fun j => Matrix.of (R j)
  have hint : ∀ j, (Matrix.of (a j) * Pm).map ψ = (Pm * Matrix.of (a' j)).map ψ := by
    intro j
    ext i l
    have h1 := isActionMatrix_subst (f := g) (f0 := f) (Y := X j) (M := Matrix.of (a j)) (ha j) (P := Pm) hP i
    have h2 := isActionMatrix_apply_subst (f := g) (hX.1 j).2 (fun l => (hf.1 l).1) (M0 := Matrix.of (a' j)) (ha' j)
      (P := Pm) hP i
    have h3 := residue_coeff_eq_of_isInvariantCotangentBasis hf (b := (Matrix.of (a j) * Pm) i) (b' := (Pm * Matrix.of (a' j)) i)
      (by have := sub_mem h2 h1; rwa [sub_sub_sub_cancel_left] at this) l
    exact congrArg (algebraMap (ResidueField O) _) h3
  have hfac : ∀ j, (Matrix.of (a' j)).map ψ = (Rm j * Pm).map ψ := by
    intro j
    ext m l
    have h1 : X j (f m) - ∑ l, (Rm j * Pm) m l * f l ∈ maximalIdeal O ^ 2 := by
      have e : X j (f m) - ∑ l, (Rm j * Pm) m l * f l =
          (X j (f m) - ∑ i, R j m i * g i) + ∑ i, R j m i * (g i - ∑ l, P i l * f l) := by
        simp only [Rm, Pm, Matrix.mul_apply, Matrix.of_apply, mul_sub, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_sub_distrib, mul_assoc]
        rw [Finset.sum_comm (f := fun x y => R j m y * (P y x * f x))]
        ring
      rw [e]; exact add_mem (hR j m) (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hP i))
    have h3 := residue_coeff_eq_of_isInvariantCotangentBasis hf (b := a' j m) (b' := (Rm j * Pm) m)
      (by have := sub_mem h1 (ha' j m); rwa [sub_sub_sub_cancel_left] at this) l
    exact congrArg (algebraMap (ResidueField O) _) h3
  refine isStronglyGood_forall_bases hSG hX hf ha' cv hcv ?_
  obtain ⟨n, hn⟩ := hnil
  set M := ∑ j, cv j • (Matrix.of (a j)).map ψ with hM
  set M' := ∑ j, cv j • (Matrix.of (a' j)).map ψ with hM'
  set Rc := ∑ j, cv j • (Rm j).map ψ with hRc
  have hn' : M ^ n = 0 := hn
  have hMP : M * Pm.map ψ = Pm.map ψ * M' := by
    rw [hM, hM', Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, hint j]
  have hfac' : M' = Rc * Pm.map ψ := by
    rw [hM', hRc, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, ← Matrix.map_mul, hfac j]
  have hpow : ∀ m : ℕ, M ^ m * Pm.map ψ = Pm.map ψ * M' ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  refine ⟨n + 1, ?_⟩
  show M' ^ (n + 1) = 0
  calc M' ^ (n + 1) = M' * M' ^ n := pow_succ' M' n
    _ = Rc * (Pm.map ψ * M' ^ n) := by rw [← Matrix.mul_assoc, ← hfac']
    _ = 0 := by rw [← hpow, hn', Matrix.zero_mul, Matrix.mul_zero]

theorem isSingularDerivationBasis_of_adapted_basis {TT : Submodule O (Derivation k O O)} {t s : ℕ}
    (W : Fin t ⊕ Fin s → Derivation k O O) (hsp : TT = Submodule.span O (Set.range W)) (hli : LinearIndependent O W)
    (b : Fin t → O) (hb1 : ∀ i l, W (.inl i) (b l) = if i = l then 1 else 0) (hb2 : ∀ j l, W (.inr j) (b l) = 0)
    (hX : ∀ j z, W (.inr j) z ∈ maximalIdeal O) : IsSingularDerivationBasis TT (fun j => W (.inr j)) := by
  classical
  subst hsp
  have hWT : ∀ v, W v ∈ Submodule.span O (Set.range W) := fun v => Submodule.subset_span ⟨v, rfl⟩
  refine ⟨fun j => ⟨hWT _, hX j⟩, fun Z hZ => ?_, fun β hβ j => ?_⟩
  · obtain ⟨ce, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ.1
    refine ⟨fun j => ce (.inr j), ?_⟩
    rw [Fintype.sum_sum_type, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ (hWT _)
    simpa [sum_smul_derivation_apply, hb1, hb2, Fintype.sum_sum_type] using hZ.2 (b i)
  · obtain ⟨ce, hce, e'⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 hβ
    rw [Finsupp.sum_fintype _ _ (by simp)] at e'
    have := Fintype.linearIndependent_iff.1 hli (fun v => ce v - Sum.elim (fun _ => (0 : O)) β v) (by
      simp only [sub_smul, Finset.sum_sub_distrib, e']
      rw [Fintype.sum_sum_type]
      simp) (.inr j)
    rw [show β j = ce (.inr j) from (sub_eq_zero.1 this).symm]; exact hce _

end Local

theorem mem_maximalIdeal_of_rightInverse_mod {R : Type*} [CommRing R] [IsLocalRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix κ ι R) (V : Matrix ι κ R) (hE : ∀ l l', (U * V - 1 : Matrix κ κ R) l l' ∈ maximalIdeal R)
    (ζ : κ → R) (hζ : ∀ v, ∑ l, ζ l * U l v ∈ maximalIdeal R) : ∀ l, ζ l ∈ maximalIdeal R := by
  have e : ζ = Matrix.vecMul (Matrix.vecMul ζ U) V - Matrix.vecMul ζ (U * V - 1 : Matrix κ κ R) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_vecMul, Matrix.vecMul_one, sub_sub_cancel]
  intro l
  rw [e, Pi.sub_apply]
  refine sub_mem ?_ ?_
  · simp only [Matrix.vecMul, dotProduct]; exact sum_mem fun v _ => Ideal.mul_mem_right _ _ (hζ v)
  · simp only [Matrix.vecMul, dotProduct]; exact sum_mem fun l' _ => Ideal.mul_mem_left _ _ (hE l' l)

theorem mem_map_atPrime_of_iota_mem {B : Type u} [CommRing B] [IsDomain B] {P Q : Ideal B} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q)
    {z : Localization.AtPrime Q} (hz : localizationMapOfLE P Q h z ∈ maximalIdeal (Localization.AtPrime P)) :
    z ∈ P.map (algebraMap B (Localization.AtPrime Q)) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
  rw [localizationMapOfLE_mk'] at hz
  have ha : a ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime P) P a _).1 hz
  show IsLocalization.mk' (Localization.AtPrime Q) a s ∈ _
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

end Foliation.AllRanks.Local.GoodLocus
