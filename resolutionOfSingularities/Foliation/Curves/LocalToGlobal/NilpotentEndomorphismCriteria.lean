import Mathlib
import Foliation.Curves.Local.BoundedCase.CompanionMatrix

namespace Foliation.Curves.LocalToGlobal

open Polynomial Matrix Foliation.Curves.Local.BoundedCase

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section General

lemma restrict_pow_apply (f : Module.End K V) (W : Submodule K V) (hW : W ≤ W.comap f) (n : ℕ)
    (w : W) : ((((f.restrict (p := W) (q := W) (fun _ hx => hW hx)) ^ n) w : W) : V) = (f ^ n) (w : V) := by
  rw [Module.End.pow_restrict, LinearMap.restrict_apply]

theorem not_isNilpotent_of_restrict (f : Module.End K V) (W : Submodule K V)
    (hW : W ≤ W.comap f) (h : ¬ IsNilpotent (f.restrict (p := W) (q := W) (fun _ hx => hW hx))) :
    ¬ IsNilpotent f :=
  fun hf => h (Module.End.isNilpotent.restrict _ hf)

lemma pow_comp_of_intertwine {A : Type*} [AddCommGroup A] [Module K A] (f : Module.End K V)
    (h : Module.End K A) (g : A →ₗ[K] V) (hc : f ∘ₗ g = g ∘ₗ h) (n : ℕ) :
    (f ^ n) ∘ₗ g = g ∘ₗ (h ^ n) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      hc, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

theorem not_isNilpotent_of_intertwine {A : Type*} [AddCommGroup A] [Module K A]
    (f : Module.End K V) (h : Module.End K A) (g : A →ₗ[K] V) (hg : Function.Injective g)
    (hc : f ∘ₗ g = g ∘ₗ h) (hh : ¬ IsNilpotent h) : ¬ IsNilpotent f := by
  rintro ⟨n, hn⟩
  apply hh
  refine ⟨n, LinearMap.ext fun a => hg ?_⟩
  have := congrArg (fun φ => φ a) (Foliation.Curves.LocalToGlobal.pow_comp_of_intertwine f h g hc n)
  simp only [LinearMap.comp_apply, hn, LinearMap.zero_apply] at this
  rw [LinearMap.zero_apply, _root_.map_zero, ← this]

lemma pow_apply_of_eigen (f : Module.End K V) (e : V) (c : K) (hfe : f e = c • e) (n : ℕ) :
    (f ^ n) e = c ^ n • e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, _root_.map_smul, hfe, smul_smul, pow_succ, mul_comm]

theorem not_isNilpotent_of_eigen (f : Module.End K V) (e : V) (he : e ≠ 0) (c : K) (hc : c ≠ 0)
    (hfe : f e = c • e) : ¬ IsNilpotent f := by
  rintro ⟨n, hn⟩
  have := Foliation.Curves.LocalToGlobal.pow_apply_of_eigen f e c hfe n
  rw [hn, LinearMap.zero_apply] at this
  exact he ((smul_eq_zero.mp this.symm).resolve_left (pow_ne_zero n hc))

end General

section EigenSpan

variable {r : ℕ}

lemma eigen_span_stable (f : Module.End K V) (u : Fin r → V) (a : Fin r → K)
    (hfu : ∀ i, f (u i) = a i • u i) :
    Submodule.span K (Set.range u) ≤ (Submodule.span K (Set.range u)).comap f := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hfu i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem charpoly_eq_restrict_mul_mapQ [FiniteDimensional K V] (e : Module.End K V)
    (W : Submodule K V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict (p := W) (q := W) (fun _ hx => he hx)).charpoly * (W.mapQ W e he).charpoly := by
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Module.Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (V ⧸ W)
  let bQ : Module.Basis n K (V ⧸ W) := Module.Free.chooseBasis K (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (e.restrict (p := W) (q := W) (fun _ hx => he hx))
  let B : Matrix m n K := Matrix.of fun i l ↦
    ((Module.Basis.sumQuot bW bQ).repr (e ((Module.Basis.sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices h : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    have h1 := LinearMap.charpoly_toMatrix e b
    have h2 := LinearMap.charpoly_toMatrix (e.restrict (p := W) (q := W) (fun _ hx => he hx)) bW
    have h3 := LinearMap.charpoly_toMatrix (W.mapQ W e he) bQ
    rw [h, Matrix.charpoly_fromBlocks_zero₂₁] at h1
    rw [← h1, ← h2, ← h3]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, Module.Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply Module.Basis.sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← Module.Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

theorem charpoly_eq_of_eigen_span [FiniteDimensional K V] (f : Module.End K V) (u : Fin r → V)
    (hu : LinearIndependent K u) (a : Fin r → K) (hfu : ∀ i, f (u i) = a i • u i) :
    f.charpoly = (∏ i, (X - C (a i))) *
      ((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)).charpoly := by
  rw [Foliation.Curves.LocalToGlobal.charpoly_eq_restrict_mul_mapQ f _ (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)]
  congr 1
  let bU := Module.Basis.span hu
  have hmat : LinearMap.toMatrix bU bU (f.restrict (p := Submodule.span K (Set.range u)) (q := Submodule.span K (Set.range u))
      (fun _ hx => Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu hx))
      = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have h1 : f.restrict (p := Submodule.span K (Set.range u)) (q := Submodule.span K (Set.range u))
      (fun _ hx => Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu hx) (bU j) = a j • bU j := by
      ext
      simp [bU, hfu j]
    rw [h1, _root_.map_smul, bU.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have h2 := LinearMap.charpoly_toMatrix (f.restrict (p := Submodule.span K (Set.range u))
    (q := Submodule.span K (Set.range u)) (fun _ hx => Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu hx)) bU
  rw [hmat, Matrix.charpoly_diagonal] at h2
  exact h2.symm

theorem isNilpotent_iff_of_eigen_span (f : Module.End K V) (u : Fin r → V)
    (hu : LinearIndependent K u) (a : Fin r → K) (hfu : ∀ i, f (u i) = a i • u i) :
    IsNilpotent f ↔ (∀ i, a i = 0) ∧
      IsNilpotent ((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) := by
  set U := Submodule.span K (Set.range u)
  have hU := Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu
  constructor
  · intro hf
    refine ⟨fun i => ?_, Module.End.IsNilpotent.mapQ hU hf⟩
    by_contra hi
    exact Foliation.Curves.LocalToGlobal.not_isNilpotent_of_eigen f (u i) (hu.ne_zero i) (a i) hi (hfu i) hf
  · rintro ⟨ha, n, hn⟩
    have hkill : ∀ x ∈ U, f x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [hfu i, ha i, zero_smul]
      | zero => exact _root_.map_zero f
      | add x y _ _ hx hy => rw [_root_.map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [_root_.map_smul, hx, smul_zero]
    refine ⟨n + 1, LinearMap.ext fun v => ?_⟩
    rw [← Submodule.mapQ_pow] at hn
    have h1 : (f ^ n) v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have := congrArg (fun g => g (Submodule.Quotient.mk v)) hn
      simpa using this
    rw [pow_succ', Module.End.mul_apply, hkill _ h1, LinearMap.zero_apply]

theorem exists_ne_zero_or_not_isNilpotent_mapQ (f : Module.End K V) (u : Fin r → V)
    (hu : LinearIndependent K u) (a : Fin r → K) (hfu : ∀ i, f (u i) = a i • u i)
    (hf : ¬ IsNilpotent f) :
    (∃ i, a i ≠ 0) ∨
      ¬ IsNilpotent ((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) := by
  by_contra h
  push Not at h
  exact hf ((Foliation.Curves.LocalToGlobal.isNilpotent_iff_of_eigen_span f u hu a hfu).mpr h)

end EigenSpan

section Blocks

def krylovFamily (f : Module.End K V) (v : V) (q : ℕ) : Fin q → V := fun j => (f ^ (j : ℕ)) v

lemma krylovFamily_span_stable (f : Module.End K V) (v : V) (q : ℕ) (α : Fin q → K)
    (hrel : (f ^ q) v = -∑ j, α j • (f ^ (j : ℕ)) v) :
    Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)) ≤
      (Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q))).comap f := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Foliation.Curves.LocalToGlobal.krylovFamily, ← Module.End.mul_apply, ← pow_succ']
  by_cases hj : (j : ℕ) + 1 < q
  · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hj⟩, rfl⟩
  · have h : (j : ℕ) + 1 = q := by omega
    rw [h, hrel]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem toMatrix_restrict_krylovFamily_eq_companion_transpose (f : Module.End K V) (v : V) (q : ℕ) (α : Fin q → K)
    (hli : LinearIndependent K (Foliation.Curves.LocalToGlobal.krylovFamily f v q))
    (hrel : (f ^ q) v = -∑ j, α j • (f ^ (j : ℕ)) v) :
    LinearMap.toMatrix (Module.Basis.span hli) (Module.Basis.span hli)
      (f.restrict (p := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (q := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (fun _ hx => Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f v q α hrel hx)) = (companion α)ᵀ := by
  set b := Module.Basis.span hli
  ext i j
  rw [LinearMap.toMatrix_apply, transpose_apply, companion, Matrix.of_apply]
  by_cases hj : (j : ℕ) + 1 = q
  · rw [if_pos hj]
    have h1 : f.restrict (p := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (q := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (fun _ hx => Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f v q α hrel hx) (b j) = ∑ i', (-α i') • b i' := by
      ext
      simp only [b, LinearMap.restrict_apply, Module.Basis.span_apply, Submodule.coe_sum,
        Submodule.coe_smul, Foliation.Curves.LocalToGlobal.krylovFamily]
      rw [← Module.End.mul_apply, ← pow_succ', hj, hrel, ← Finset.sum_neg_distrib]
      simp [neg_smul]
    rw [h1, b.repr_sum_self]
  · rw [if_neg hj]
    have hj' : (j : ℕ) + 1 < q := by omega
    have h1 : f.restrict (p := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (q := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (fun _ hx => Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f v q α hrel hx) (b j) = b ⟨(j : ℕ) + 1, hj'⟩ := by
      ext
      simp only [b, LinearMap.restrict_apply, Module.Basis.span_apply, Foliation.Curves.LocalToGlobal.krylovFamily]
      rw [← Module.End.mul_apply, ← pow_succ']
    rw [h1, b.repr_self, Finsupp.single_apply]
    by_cases hi : (i : ℕ) = (j : ℕ) + 1
    · rw [if_pos (Fin.ext hi.symm), if_pos hi]
    · rw [if_neg (fun h => hi (congrArg Fin.val h).symm), if_neg hi]

theorem isNilpotent_restrict_krylovFamily_iff (f : Module.End K V) (v : V) (q : ℕ) (α : Fin q → K)
    (hli : LinearIndependent K (Foliation.Curves.LocalToGlobal.krylovFamily f v q))
    (hrel : (f ^ q) v = -∑ j, α j • (f ^ (j : ℕ)) v) :
    IsNilpotent (f.restrict (p := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (q := Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f v q)))
        (fun _ hx => Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f v q α hrel hx)) ↔ α = 0 := by
  rw [← LinearMap.isNilpotent_toMatrix_iff (Module.Basis.span hli), Foliation.Curves.LocalToGlobal.toMatrix_restrict_krylovFamily_eq_companion_transpose f v q α hli hrel,
    isNilpotent_companion_transpose_iff]

theorem isNilpotent_iff_restrict_of_iSup_eq_top {ι : Type*} [Finite ι] (f : Module.End K V)
    (W : ι → Submodule K V) (hW : ∀ k, W k ≤ (W k).comap f) (hsp : ⨆ k, W k = ⊤) :
    IsNilpotent f ↔ ∀ k, IsNilpotent (f.restrict (p := W k) (q := W k) (fun _ hx => hW k hx)) := by
  constructor
  · intro hf k
    exact Module.End.isNilpotent.restrict _ hf
  · intro h
    choose n hn using h
    cases nonempty_fintype ι
    refine ⟨Finset.univ.sup n, ?_⟩
    have hle : ∀ k, W k ≤ LinearMap.ker (f ^ Finset.univ.sup n) := by
      intro k w hw
      rw [LinearMap.mem_ker]
      have := Foliation.Curves.LocalToGlobal.restrict_pow_apply f (W k) (hW k) (Finset.univ.sup n) ⟨w, hw⟩
      rw [pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ k)) (hn k)] at this
      simpa using this.symm
    have htop : LinearMap.ker (f ^ Finset.univ.sup n) = ⊤ :=
      eq_top_iff.mpr (hsp ▸ iSup_le hle)
    exact LinearMap.ker_eq_top.mp htop

theorem isNilpotent_iff_forall_eq_zero_of_iSup_span_krylovFamily_eq_top {ι : Type*} [Finite ι] (f : Module.End K V) (v : ι → V)
    (q : ι → ℕ) (α : ∀ k, Fin (q k) → K) (hli : ∀ k, LinearIndependent K (Foliation.Curves.LocalToGlobal.krylovFamily f (v k) (q k)))
    (hrel : ∀ k, (f ^ q k) (v k) = -∑ j, α k j • (f ^ (j : ℕ)) (v k))
    (hsp : ⨆ k, Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily f (v k) (q k))) = ⊤) :
    IsNilpotent f ↔ ∀ k, α k = 0 := by
  rw [Foliation.Curves.LocalToGlobal.isNilpotent_iff_restrict_of_iSup_eq_top f _
    (fun k => Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f (v k) (q k) (α k) (hrel k)) hsp]
  exact forall_congr' fun k => Foliation.Curves.LocalToGlobal.isNilpotent_restrict_krylovFamily_iff f (v k) (q k) (α k) (hli k) (hrel k)

theorem exists_ne_zero_of_not_isNilpotent {r : ℕ} (f : Module.End K V) (u : Fin r → V)
    (hu : LinearIndependent K u) (a : Fin r → K) (hfu : ∀ i, f (u i) = a i • u i)
    {ι : Type*} [Finite ι] (v : ι → V ⧸ Submodule.span K (Set.range u)) (q : ι → ℕ)
    (α : ∀ k, Fin (q k) → K)
    (hli : ∀ k, LinearIndependent K
      (Foliation.Curves.LocalToGlobal.krylovFamily ((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) (v k) (q k)))
    (hrel : ∀ k, (((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) ^ q k)
      (v k) = -∑ j, α k j •
        (((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) ^ (j : ℕ)) (v k))
    (hsp : ⨆ k, Submodule.span K (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily
      ((Submodule.span K (Set.range u)).mapQ _ f (Foliation.Curves.LocalToGlobal.eigen_span_stable f u a hfu)) (v k) (q k))) = ⊤)
    (hf : ¬ IsNilpotent f) :
    (∃ i, a i ≠ 0) ∨ ∃ k j, α k j ≠ 0 := by
  rcases exists_ne_zero_or_not_isNilpotent_mapQ f u hu a hfu hf with h | h
  · exact Or.inl h
  · right
    by_contra hc
    push Not at hc
    exact h ((Foliation.Curves.LocalToGlobal.isNilpotent_iff_forall_eq_zero_of_iSup_span_krylovFamily_eq_top _ v q α hli hrel hsp).mpr fun k => _root_.funext (hc k))

theorem not_isNilpotent_of_diagonal_and_companion_blocks {ι κ : Type*} (f : Module.End K V) (q : κ → ℕ)
    (e : ι ⊕ (Σ k, Fin (q k)) → V) (he : LinearIndependent K e) (c : ι → K)
    (β : ∀ k, Fin (q k) → K)
    (hdiag : ∀ i, f (e (.inl i)) = c i • e (.inl i))
    (hstep : ∀ k (j : Fin (q k)) (hj : (j : ℕ) + 1 < q k),
      f (e (.inr ⟨k, j⟩)) = e (.inr ⟨k, ⟨(j : ℕ) + 1, hj⟩⟩))
    (hlast : ∀ k (j : Fin (q k)), (j : ℕ) + 1 = q k →
      f (e (.inr ⟨k, j⟩)) = ∑ j', β k j' • e (.inr ⟨k, j'⟩))
    (hne : (∃ i, c i ≠ 0) ∨ ∃ k j, β k j ≠ 0) : ¬ IsNilpotent f := by
  rcases hne with ⟨i, hi⟩ | ⟨k, j0, hkj⟩
  · exact Foliation.Curves.LocalToGlobal.not_isNilpotent_of_eigen f _ (he.ne_zero _) _ hi (hdiag i)
  · have hq : 0 < q k := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
    set v := e (.inr ⟨k, ⟨0, hq⟩⟩) with hv
    have hpow : ∀ (m : ℕ) (hm : m < q k), (f ^ m) v = e (.inr ⟨k, ⟨m, hm⟩⟩) := by
      intro m
      induction m with
      | zero => intro hm; simp [hv]
      | succ m ih =>
        intro hm
        rw [pow_succ', Module.End.mul_apply, ih (by omega), hstep k ⟨m, by omega⟩ hm]
    have hbv : Foliation.Curves.LocalToGlobal.krylovFamily f v (q k) = fun j => e (.inr ⟨k, j⟩) := by
      funext j
      exact hpow j j.isLt
    have hli : LinearIndependent K (Foliation.Curves.LocalToGlobal.krylovFamily f v (q k)) := by
      rw [hbv]
      exact he.comp _ (fun j j' h => by
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h)
    have hrel : (f ^ q k) v = -∑ j, (-β k) j • (f ^ (j : ℕ)) v := by
      obtain ⟨m, hm⟩ : ∃ m, q k = m + 1 := ⟨q k - 1, by omega⟩
      have hlast' := hlast k ⟨m, by omega⟩ hm.symm
      rw [show (f ^ q k) v = f ((f ^ m) v) by rw [hm, pow_succ', Module.End.mul_apply],
        hpow m (by omega), hlast', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpow j j.isLt, Pi.neg_apply, neg_smul, neg_neg]
    refine Foliation.Curves.LocalToGlobal.not_isNilpotent_of_restrict f _ (Foliation.Curves.LocalToGlobal.krylovFamily_span_stable f v (q k) (-β k) hrel) ?_
    rw [Foliation.Curves.LocalToGlobal.isNilpotent_restrict_krylovFamily_iff f v (q k) (-β k) hli hrel]
    intro h
    apply hkj
    have := congrFun h j0
    simpa using this

end Blocks

section OneDimensionalExamples

example : LinearIndependent ℚ (Foliation.Curves.LocalToGlobal.krylovFamily (LinearMap.id : Module.End ℚ ℚ) 1 1) ∧
    ((LinearMap.id : Module.End ℚ ℚ) ^ 1) 1 =
      -∑ j : Fin 1, (fun _ => (-1 : ℚ)) j • ((LinearMap.id : Module.End ℚ ℚ) ^ (j : ℕ)) 1 := by
  constructor
  · rw [linearIndependent_unique_iff]
    simp [Foliation.Curves.LocalToGlobal.krylovFamily]
  · simp

example : LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℚ)) ∧
    ∀ i : Fin 1, (LinearMap.id : Module.End ℚ ℚ) ((fun _ : Fin 1 => (1 : ℚ)) i) =
      (fun _ : Fin 1 => (1 : ℚ)) i • (fun _ : Fin 1 => (1 : ℚ)) i :=
  ⟨linearIndependent_unique_iff.mpr one_ne_zero, fun _ => by simp⟩

end OneDimensionalExamples

end Foliation.Curves.LocalToGlobal
