import Mathlib
import ResolutionCharZero.ForMathlib.RegularLocalRing
import Foliation.AllRanks.Local.GoodLocus.FlatBaseChangeStatements
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodIndependentOfBasis

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

theorem derivation_smul_lie_eq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (a : A) (X W : Derivation k A A) :
    ⁅a • X, W⁆ = a • ⁅X, W⁆ - W a • X := by
  ext g
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply,
    Derivation.leibniz]
  ring

theorem derivation_lie_smul_eq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (a : A) (X W : Derivation k A A) :
    ⁅W, a • X⁆ = a • ⁅W, X⁆ + W a • X := by
  ext g
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.leibniz]
  ring

theorem span_lie_closed_of_lie_mem_span {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (S : Set (Derivation k A A))
    (hS : ∀ X ∈ S, ∀ Y ∈ S, ⁅X, Y⁆ ∈ Submodule.span A S) :
    ∀ X ∈ Submodule.span A S, ∀ Y ∈ Submodule.span A S, ⁅X, Y⁆ ∈ Submodule.span A S := by
  have inner : ∀ X ∈ S, ∀ Y ∈ Submodule.span A S, ⁅X, Y⁆ ∈ Submodule.span A S := by
    intro X hX Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY => exact hS X hX Y hY
    | zero => simp
    | add Y1 Y2 _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
    | smul a Y hYs h =>
      rw [derivation_lie_smul_eq]
      exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hYs)
  intro X hX Y hY
  induction hX using Submodule.span_induction with
  | mem X hX => exact inner X hX Y hY
  | zero => simp
  | add X1 X2 _ _ h1 h2 => rw [add_lie]; exact add_mem h1 h2
  | smul a X hXs h =>
    rw [derivation_smul_lie_eq]
    exact sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hXs)

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O']

theorem derivation_sum_smul_apply_algebra {A : Type*} [CommRing A] [Algebra k A] {s : ℕ} (P : Fin s → A)
    (X : Fin s → Derivation k A A) (g : A) : (∑ j, P j • X j) g = ∑ j, P j * X j g := by
  classical
  have : ∀ (t : Finset (Fin s)), (∑ j ∈ t, P j • X j) g = ∑ j ∈ t, P j * X j g := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl
  exact this _

theorem isDerivationExtension_map_sum_smul {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}
    (hext : IsDerivationExtension TT ext) {s : ℕ} (b : Fin s → O) (X : Fin s → Derivation k O O) (hX : ∀ j, X j ∈ TT) :
    ext (∑ j, b j • X j) = ∑ j, algebraMap O O' (b j) • ext (X j) := by
  classical
  have : ∀ (t : Finset (Fin s)), ext (∑ j ∈ t, b j • X j) = ∑ j ∈ t, algebraMap O O' (b j) • ext (X j) ∧
      ∑ j ∈ t, b j • X j ∈ TT := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h0 := hext.map_smul 0 0 TT.zero_mem
      simp only [zero_smul, map_zero] at h0
      simpa using h0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, TT.add_mem (TT.smul_mem _ (hX a)) ih.2⟩
      rw [hext.map_add _ (TT.smul_mem _ (hX a)) _ ih.2, hext.map_smul _ _ (hX a), ih.1]
  exact (this _).1

theorem isDerivationExtension_basis_linearIndependent [IsRegularLocalRing O] [Module.Flat O O'] (TT : Submodule O (Derivation k O O))
    {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) :
    LinearIndependent O' (fun i => ext (Z i : Derivation k O O)) := by
  classical
  have := IsRegularLocalRing.isDomain O
  let K := FractionRing O
  let v : O → (Fin ρ → K) := fun f t => algebraMap O K ((Z t : Derivation k O O) f)

  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have hφv : ∀ f, φ (v f) = 0 := fun f => by
      have : φ (v f) ∈ (Submodule.span K (Set.range v)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨f, rfl⟩)
      rw [hφ] at this; exact this
    let lam : Fin ρ → K := fun t => φ (Pi.single t 1)
    have hφeq : ∀ w : Fin ρ → K, φ w = ∑ t, w t * lam t := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show Pi.single t (w t) = w t • (Pi.single t 1 : Fin ρ → K) by
        ext u; by_cases h : u = t <;> simp [h, Pi.single_apply]]
      rw [map_smul, smul_eq_mul]
    obtain ⟨dd, hdd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      (Finset.univ.image lam)
    have hn : ∀ t, ∃ n : O, algebraMap O K n = (dd : O) • lam t := fun t =>
      hdd (lam t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    choose n hn using hn
    have hsum0 : ∑ t, n t • (Z t : Derivation k O O) = 0 := by
      ext f
      rw [derivation_sum_smul_apply_algebra, Derivation.zero_apply]
      apply IsFractionRing.injective O K
      rw [map_sum, map_zero]
      have := hφv f
      rw [hφeq] at this
      calc ∑ t, algebraMap O K (n t * (Z t : Derivation k O O) f)
          = (dd : O) • ∑ t, v f t * lam t := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_mul, hn t, Algebra.smul_def, Algebra.smul_def]; simp only [v]; ring
        _ = 0 := by rw [this, smul_zero]
    have hsum0' : ∑ t, n t • Z t = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum] using hsum0
    have hn0 := Fintype.linearIndependent_iff.1 Z.linearIndependent n hsum0'
    apply hφ0
    refine LinearMap.ext fun w => ?_
    rw [hφeq, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := hn t
    rw [hn0 t, map_zero, Algebra.smul_def] at h1
    have hd : algebraMap O K (dd : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors dd.2
    have : lam t = 0 := (mul_eq_zero.1 h1.symm).resolve_left hd
    rw [this, mul_zero]

  obtain ⟨g, hgS, hgspan, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  have hcard : Module.finrank K (Submodule.span K (Set.range v)) = ρ := by
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  choose fu hfu using hgS
  let fρ : Fin ρ → O := fun u => fu (Fin.cast hcard.symm u)
  let AO : Matrix (Fin ρ) (Fin ρ) O := Matrix.of fun u t => (Z t : Derivation k O O) (fρ u)
  have hrows : LinearIndependent K (AO.map (algebraMap O K)).row := by
    have : (AO.map (algebraMap O K)).row = g ∘ Fin.cast hcard.symm := by
      funext u; funext t; rw [Function.comp_apply, ← hfu]; rfl
    rw [this]; exact hgli.comp _ (Fin.cast_injective _)
  have hdetK := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  have hdet0 : AO.det ≠ 0 := by
    intro h0
    have e : (AO.map (algebraMap O K)).det = algebraMap O K AO.det := (RingHom.map_det _ _).symm
    have : (AO.map (algebraMap O K)).det = 0 := by rw [e, h0, map_zero]
    rw [Matrix.isUnit_iff_isUnit_det, this] at hdetK
    exact not_isUnit_zero hdetK
  have hreg : IsSMulRegular O' (algebraMap O O' AO.det) :=
    IsSMulRegular.of_flat (show IsSMulRegular O AO.det from fun x y h => mul_left_cancel₀ hdet0 h)

  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hrow : ∀ u, ∑ t, algebraMap O O' (AO u t) * a t = 0 := by
    intro u
    have := congrArg (fun D : Derivation k O' O' => D (algebraMap O O' (fρ u))) ha
    simp only [derivation_sum_smul_apply_algebra, Derivation.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hext.apply_algebraMap _ (Z t).2, mul_comm]; rfl
  have hmv : (AO.map (algebraMap O O')).mulVec a = 0 := by
    funext u; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; exact hrow u
  have hadj := congrArg (fun w => (AO.map (algebraMap O O')).adjugate.mulVec w) hmv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  have e : (AO.map (algebraMap O O')).det = algebraMap O O' AO.det := (RingHom.map_det _ _).symm
  rw [e] at hadj
  intro t
  have h1 := congrFun hadj t
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  exact hreg (by simpa [smul_eq_mul] using h1)

end Foliation.AllRanks.Local.GoodLocus
