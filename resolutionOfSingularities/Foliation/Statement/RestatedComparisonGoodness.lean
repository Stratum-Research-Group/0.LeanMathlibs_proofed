import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Statement.RestatedLocalReduction
namespace Foliation.Statement end Foliation.Statement

universe u v

namespace Foliation.Statement.Restated

open IsLocalRing

section Mat
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {c : ℕ}

theorem pow_apply_basis (op : Module.End K V) (e : Fin c → V) (M : Matrix (Fin c) (Fin c) K)
    (h : ∀ i, op (e i) = ∑ l, M i l • e l) (N : ℕ) (i : Fin c) :
    (op ^ N) (e i) = ∑ l, (M ^ N) i l • e l := by
  induction N generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply, h i, map_sum]
    simp_rw [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_smul]

theorem matrix_pow_eq_zero (op : Module.End K V) (e : Fin c → V) (he : LinearIndependent K e)
    (M : Matrix (Fin c) (Fin c) K) (h : ∀ i, op (e i) = ∑ l, M i l • e l) (N : ℕ)
    (hN : ∀ i, (op ^ N) (e i) = 0) : M ^ N = 0 := by
  ext i l
  have := hN i
  rw [pow_apply_basis op e M h N i] at this
  exact (Fintype.linearIndependent_iff.1 he) _ this l

theorem pow_eq_zero_on_span (op : Module.End K V) (e : Fin c → V) (M : Matrix (Fin c) (Fin c) K)
    (h : ∀ i, op (e i) = ∑ l, M i l • e l) (N : ℕ) (hM : M ^ N = 0) :
    ∀ z ∈ Submodule.span K (Set.range e), (op ^ N) z = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [pow_apply_basis op e M h N i, hM]; simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

end Mat

section SG
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem smul_apply_mem {TT : Submodule O (Derivation k O O)} {Y : Derivation k O O}
    (hY : Y ∈ (maximalIdeal O) • TT) {f : O} (hf : ∀ X ∈ TT, X f ∈ maximalIdeal O) :
    Y f ∈ maximalIdeal O ^ 2 := by
  induction hY using Submodule.smul_induction_on' with
  | smul r hr Z hZ =>
    rw [Derivation.smul_apply, smul_eq_mul, pow_two]; exact Ideal.mul_mem_mul hr (hf Z hZ)
  | add Y _ Z _ ihY ihZ => rw [Derivation.add_apply]; exact Ideal.add_mem _ ihY ihZ

theorem form_eq_zero_of_mem_smul {TT : Submodule O (Derivation k O O)} (l : TT →ₗ[O] ResidueField O) {Y : Derivation k O O}
    (hY : Y ∈ (maximalIdeal O) • TT) : ∀ hT : Y ∈ TT, l ⟨Y, hT⟩ = 0 := by
  induction hY using Submodule.smul_induction_on' with
  | smul r hr Z hZ =>
    intro hT
    have : (⟨r • Z, hT⟩ : TT) = r • ⟨Z, hZ⟩ := rfl
    rw [this, map_smul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff r).2 hr, zero_mul]
  | add Y hY' Z hZ' ihY ihZ =>
    intro hT
    have hYT : Y ∈ TT := (Submodule.smul_le_right : (maximalIdeal O) • TT ≤ TT) hY'
    have hZT : Z ∈ TT := (Submodule.smul_le_right : (maximalIdeal O) • TT ≤ TT) hZ'
    have : (⟨Y + Z, hT⟩ : TT) = ⟨Y, hYT⟩ + ⟨Z, hZT⟩ := rfl
    rw [this, map_add, ihY hYT, ihZ hZT, add_zero]

noncomputable def cotangentClass (f : maximalIdeal O) : CotangentSpace O := (maximalIdeal O).toCotangent f

theorem cotangentClass_eq_sum {f : maximalIdeal O} {c : ℕ} (g : Fin c → maximalIdeal O) (a : Fin c → O)
    (h : (f : O) - ∑ l, a l * (g l : O) ∈ maximalIdeal O ^ 2) :
    cotangentClass f = ∑ l, residue O (a l) • cotangentClass (g l) := by
  have h0 : (maximalIdeal O).toCotangent (f - ∑ l, a l • g l) = 0 := by
    rw [Ideal.toCotangent_eq_zero]; simpa [smul_eq_mul] using h
  rw [map_sub, sub_eq_zero, map_sum] at h0
  rw [cotangentClass, h0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, cotangentClass, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]

end SG

section SGmain
open TensorProduct
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k O O) (x : O) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

theorem cotangentClass_linearIndependent {TT : Submodule O (Derivation k O O)} {c : ℕ} {f : Fin c → O}
    (hf : RationalCharts.IsInvariantCotangentBasis TT f) :
    LinearIndependent (ResidueField O) (fun i => cotangentClass (⟨f i, (hf.1 i).1⟩ : maximalIdeal O)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose bb hbb using fun i => IsLocalRing.residue_surjective (g i)
  have h0 : (maximalIdeal O).toCotangent (∑ i, bb i • (⟨f i, (hf.1 i).1⟩ : maximalIdeal O)) = 0 := by
    rw [map_sum]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hbb i, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]; rfl
  rw [Ideal.toCotangent_eq_zero] at h0
  have h1 : ∑ i, bb i * f i ∈ maximalIdeal O ^ 2 := by simpa [smul_eq_mul] using h0
  rw [← hbb i, IsLocalRing.residue_eq_zero_iff]
  exact hf.2.2 bb h1 i

theorem isStronglyGood_of_restated_isStronglyGood (TT : Submodule O (Derivation k O O)) (h : RationalCharts.IsStronglyGood TT) :
    IsStronglyGood TT := by
  obtain ⟨s, c, X, f, a, hX, hf, ha, hnil⟩ := h
  intro s' X' hT hX' c' hl ⟨N, hN⟩
  obtain ⟨l, hl⟩ := hl
  have hb : ∀ j', ∃ b : Fin s → O, X' j' - ∑ j, b j • X j ∈ (maximalIdeal O) • TT :=
    fun j' => hX.2.1 _ ⟨hT j', hX' j'⟩
  choose b hb using hb
  have hXT : ∀ j, X j ∈ TT := fun j => (hX.1 j).1
  let res : O → ResidueFieldAlgClosure O := fun x => algebraMap (ResidueField O) _ (residue O x)
  let cv : Fin s → ResidueFieldAlgClosure O := fun j => ∑ j', c' j' * res (b j' j)

  have hcv : cv ≠ 0 := by
    intro hcv0
    apply hl
    have hlX : ∀ j', l ⟨X' j', hT j'⟩ = ∑ j, residue O (b j' j) * l ⟨X j, hXT j⟩ := by
      intro j'
      have hmem : X' j' - ∑ j, b j' j • X j ∈ TT :=
        (Submodule.smul_le_right : (maximalIdeal O) • TT ≤ TT) (hb j')
      have h0 := form_eq_zero_of_mem_smul l (hb j') hmem
      have hsplit : (⟨X' j' - ∑ j, b j' j • X j, hmem⟩ : TT) =
          ⟨X' j', hT j'⟩ - ∑ j, b j' j • (⟨X j, hXT j⟩ : TT) := by
        ext1; simp
      rw [hsplit, map_sub, map_sum, sub_eq_zero] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, _root_.Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
    calc ∑ j', c' j' * algebraMap (ResidueField O) (ResidueFieldAlgClosure O) (l ⟨X' j', hT j'⟩)
        = ∑ j, cv j * algebraMap (ResidueField O) (ResidueFieldAlgClosure O) (l ⟨X j, hXT j⟩) := by
          simp only [hlX, map_sum, _root_.map_mul, Finset.mul_sum, cv, res, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          ring
      _ = 0 := by simp [hcv0]
  let Mc : Matrix (Fin c) (Fin c) (ResidueFieldAlgClosure O) :=
    Matrix.of (fun i l : Fin c => ∑ j, cv j * res (a j i l))
  have hMc : (∑ j, cv j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) = Mc := by
    ext i l; simp [Mc, Matrix.sum_apply, res]
  apply hnil cv hcv
  rw [hMc]
  refine ⟨N, ?_⟩
  let fm : Fin c → maximalIdeal O := fun i => ⟨f i, (hf.1 i).1⟩
  let e : Fin c → ResidueFieldAlgClosure O ⊗[ResidueField O] CotangentSpace O :=
    fun i => (1 : ResidueFieldAlgClosure O) ⊗ₜ cotangentClass (fm i)
  have he : LinearIndependent (ResidueFieldAlgClosure O) e :=
    Module.Flat.linearIndependent_one_tmul (cotangentClass_linearIndependent hf)
  have hemem : ∀ i, e i ∈ stableCotangentBaseChange TT := by
    intro i
    refine Submodule.subset_span ⟨cotangentClass (fm i), Submodule.subset_span ⟨fm i, hf.1 i, rfl⟩, rfl⟩

  have hX'f : ∀ j' i, cotangentClass (⟨X' j' (f i), hX' j' (f i)⟩ : maximalIdeal O) =
      ∑ l, residue O (∑ j, b j' j * a j i l) • cotangentClass (fm l) := by
    intro j' i
    apply cotangentClass_eq_sum fm
    have hY := smul_apply_mem (hb j') (hf.1 i).2
    have hsum : ∑ j, b j' j * (X j (f i) - ∑ l, a j i l * f l) ∈ maximalIdeal O ^ 2 :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ha j i)
    have key : X' j' (f i) - ∑ l, (∑ j, b j' j * a j i l) * (fm l : O) =
        (X' j' - ∑ j, b j' j • X j) (f i) + ∑ j, b j' j * (X j (f i) - ∑ l, a j i l * f l) := by
      simp only [fm, Derivation.sub_apply, derivation_sum_apply, Derivation.smul_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun l j => b j' j * a j i l * f l)]
      simp only [mul_assoc]
      ring
    rw [key]; exact Ideal.add_mem _ hY hsum
  have hop : ∀ i, (∑ j', c' j' • (linearPart (X' j') (hX' j')).baseChange
      (ResidueFieldAlgClosure O)) (e i) = ∑ l, Mc i l • e l := by
    intro i
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, e, LinearMap.baseChange_tmul]
    have hl' : ∀ j', linearPart (X' j') (hX' j') (cotangentClass (fm i)) =
        ∑ l, residue O (∑ j, b j' j * a j i l) • cotangentClass (fm l) := fun j' => hX'f j' i
    simp only [hl', TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum]
    have hsm : ∀ (r : ResidueField O) (x : ResidueFieldAlgClosure O ⊗[ResidueField O] CotangentSpace O),
        r • x = (algebraMap (ResidueField O) (ResidueFieldAlgClosure O) r) • x :=
      fun r x => (algebraMap_smul _ r x).symm
    simp only [hsm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Mc, Matrix.of_apply, cv, res, map_sum, _root_.map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  exact matrix_pow_eq_zero _ e he Mc hop N (fun i => hN _ (hemem i))

end SGmain

section Families
variable {O : Type v} [CommRing O] [IsLocalRing O]

theorem exists_ext_family {M : Type*} [AddCommGroup M] [Module O M] (N P : Submodule O M)
    (hP : (maximalIdeal O) • N ≤ P) (hN : N.FG) {s : ℕ} (X : Fin s → M) (hXN : ∀ j, X j ∈ N)
    (hXind : ∀ b : Fin s → O, ∑ j, b j • X j ∈ P → ∀ j, b j ∈ maximalIdeal O) :
    ∃ (q : ℕ) (Z : Fin q → M), (∀ t, Z t ∈ N) ∧
      (∀ y ∈ N, ∃ (bX : Fin s → O) (bZ : Fin q → O), y - ∑ j, bX j • X j - ∑ t, bZ t • Z t ∈ P) ∧
      ∀ (bX : Fin s → O) (bZ : Fin q → O), ∑ j, bX j • X j + ∑ t, bZ t • Z t ∈ P →
        (∀ j, bX j ∈ maximalIdeal O) ∧ ∀ t, bZ t ∈ maximalIdeal O := by
  classical
  let Q : ℕ → Prop := fun q => ∃ Z : Fin q → M, (∀ t, Z t ∈ N) ∧
      ∀ y ∈ N, ∃ (bX : Fin s → O) (bZ : Fin q → O), y - ∑ j, bX j • X j - ∑ t, bZ t • Z t ∈ P
  have hex : ∃ q, Q q := by
    obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
    refine ⟨q, G, fun t => hG ▸ Submodule.subset_span ⟨t, rfl⟩, fun y hy => ?_⟩
    rw [← hG, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    exact ⟨0, c, by simp [hc]⟩
  obtain ⟨Z, hZN, hZsp⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Z, hZN, hZsp, ?_⟩
  intro bX bZ hmem

  have hZm : ∀ t, bZ t ∈ maximalIdeal O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0⟩ := hcon
    obtain ⟨q', hq'⟩ : ∃ q', Nat.find hex = q' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Fin.pos t0)).symm⟩
    have hu : IsUnit (bZ t0) := by
      by_contra h; exact ht0 ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, hv⟩ : ∃ v : O, v * bZ t0 = 1 := ⟨((hu.unit⁻¹ : Oˣ) : O), hu.val_inv_mul⟩
    apply Nat.find_min hex (m := q') (by omega)

    revert Z bZ t0
    rw [hq']
    intro Z hZN hZsp bZ hmem t0 ht0 hu hv
    refine ⟨fun t => Z (t0.succAbove t), fun t => hZN _, fun y hy => ?_⟩
    obtain ⟨cX, cZ, hc⟩ := hZsp y hy
    refine ⟨fun j => cX j - cZ t0 * v * bX j, fun t => cZ (t0.succAbove t) - cZ t0 * v * bZ (t0.succAbove t), ?_⟩
    have key : y - ∑ j, (cX j - cZ t0 * v * bX j) • X j -
        ∑ t, (cZ (t0.succAbove t) - cZ t0 * v * bZ (t0.succAbove t)) • Z (t0.succAbove t) =
        (y - ∑ j, cX j • X j - ∑ t, cZ t • Z t) + (cZ t0 * v) • (∑ j, bX j • X j + ∑ t, bZ t • Z t) := by
      rw [Fin.sum_univ_succAbove (fun t => cZ t • Z t) t0, Fin.sum_univ_succAbove (fun t => bZ t • Z t) t0]
      simp only [sub_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul]
      have h1 : cZ t0 * v * bZ t0 = cZ t0 := by rw [mul_assoc, hv, mul_one]
      rw [h1]
      abel
    rw [key]
    exact P.add_mem hc (P.smul_mem _ hmem)
  refine ⟨fun j => ?_, hZm⟩
  have hZP : ∑ t, bZ t • Z t ∈ P :=
    hP (Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (hZm t) (hZN t))
  have : ∑ j, bX j • X j ∈ P := by
    have := P.sub_mem hmem hZP
    simpa using this
  exact hXind bX this j

theorem exists_coord_form {M : Type*} [AddCommGroup M] [Module O M] (N P : Submodule O M)
    (hP : (maximalIdeal O) • N ≤ P) (hN : N.FG) {s : ℕ} (X : Fin s → M) (hXN : ∀ j, X j ∈ N)
    (hXind : ∀ b : Fin s → O, ∑ j, b j • X j ∈ P → ∀ j, b j ∈ maximalIdeal O) (j0 : Fin s) :
    ∃ l : N →ₗ[O] ResidueField O, ∀ j, l ⟨X j, hXN j⟩ = if j = j0 then 1 else 0 := by
  classical
  obtain ⟨q, Z, hZN, hsp, hind⟩ := exists_ext_family N P hP hN X hXN hXind
  choose bX bZ hb using hsp

  have huniq : ∀ (y : M) (cX : Fin s → O) (cZ : Fin q → O) (dX : Fin s → O) (dZ : Fin q → O),
      y - ∑ j, cX j • X j - ∑ t, cZ t • Z t ∈ P → y - ∑ j, dX j • X j - ∑ t, dZ t • Z t ∈ P →
      ∀ j, residue O (cX j) = residue O (dX j) := by
    intro y cX cZ dX dZ h1 h2 j
    have h3 := P.sub_mem h2 h1
    have h4 : ∑ j, (cX j - dX j) • X j + ∑ t, (cZ t - dZ t) • Z t ∈ P := by
      convert h3 using 1
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    have := (hind _ _ h4).1 j
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact this
  refine ⟨{ toFun := fun y => residue O (bX y y.2 j0),
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro y1 y2
    rw [← map_add]
    refine huniq ((y1 : M) + y2) _ _ (fun j => bX y1 y1.2 j + bX y2 y2.2 j)
      (fun t => bZ y1 y1.2 t + bZ y2 y2.2 t) (hb _ (y1 + y2).2) ?_ j0
    convert P.add_mem (hb _ y1.2) (hb _ y2.2) using 1
    simp only [add_smul, Finset.sum_add_distrib]; abel
  · intro r y
    simp only [RingHom.id_apply, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, ← map_mul]
    refine huniq (r • (y : M)) _ _ (fun j => r * bX y y.2 j) (fun t => r * bZ y y.2 t) (hb _ (r • y).2) ?_ j0
    convert P.smul_mem r (hb _ y.2) using 1
    simp only [smul_sub, Finset.smul_sum, smul_smul]
  · intro j
    show residue O (bX (X j) (hXN j) j0) = _
    have h0 : X j - ∑ j', (if j' = j then (1 : O) else 0) • X j' - ∑ t, (0 : O) • Z t ∈ P := by
      simp
    rw [huniq (X j) _ _ _ _ (hb _ (hXN j)) h0 j0]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

end Families

section SGblind
open TensorProduct
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O] [IsLocalRing O]

def stableIdeal (TT : Submodule O (Derivation k O O)) : Ideal O where
  carrier := stableMaxIdealSet TT
  add_mem' := fun {a b} ha hb => ⟨Ideal.add_mem _ ha.1 hb.1, fun X hX => by
    rw [map_add]; exact Ideal.add_mem _ (ha.2 X hX) (hb.2 X hX)⟩
  zero_mem' := ⟨Ideal.zero_mem _, fun X _ => by simp⟩
  smul_mem' := fun r {a} ha => ⟨Ideal.mul_mem_left _ r ha.1, fun X hX => by
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (ha.2 X hX)) (Ideal.mul_mem_right _ _ ha.1)⟩

def _root_.Foliation.Statement.mapsIntoMaxIdealSubmodule (TT : Submodule O (Derivation k O O)) : Submodule O (Derivation k O O) where
  carrier := {X | X ∈ TT ∧ MapsIntoMaxIdeal X}
  add_mem' := fun ha hb => ⟨TT.add_mem ha.1 hb.1, fun f => by
    rw [Derivation.add_apply]; exact Ideal.add_mem _ (ha.2 f) (hb.2 f)⟩
  zero_mem' := ⟨TT.zero_mem, fun f => by simp⟩
  smul_mem' := fun r X hX => ⟨TT.smul_mem r hX.1, fun f => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ r (hX.2 f)⟩

theorem mapsIntoMaxIdealSubmodule_le (TT : Submodule O (Derivation k O O)) : mapsIntoMaxIdealSubmodule TT ≤ TT := fun _ h => h.1

theorem restated_isStronglyGood_of_isStronglyGood [IsNoetherianRing O] (TT : Submodule O (Derivation k O O)) (hfg : TT.FG)
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) (h : IsStronglyGood TT) : RationalCharts.IsStronglyGood TT := by
  classical

  have hiifg : (mapsIntoMaxIdealSubmodule TT).FG := by
    haveI : Module.Finite O TT := Module.Finite.iff_fg.2 hfg
    have h1 : ((mapsIntoMaxIdealSubmodule TT).comap TT.subtype).FG := IsNoetherian.noetherian _
    have h2 := h1.map TT.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 (mapsIntoMaxIdealSubmodule_le TT)] at h2
  have hPii : (maximalIdeal O) • mapsIntoMaxIdealSubmodule TT ≤ (maximalIdeal O) • TT := Submodule.smul_mono le_rfl (mapsIntoMaxIdealSubmodule_le TT)
  obtain ⟨s, Xb, hXbN, hXbsp, hXbind⟩ := exists_ext_family (mapsIntoMaxIdealSubmodule TT) ((maximalIdeal O) • TT) hPii hiifg
    (Fin.elim0 : Fin 0 → Derivation k O O) (fun j => j.elim0) (fun _ _ j => j.elim0)
  have hIi : RationalCharts.IsSingularDerivationBasis TT Xb := by
    refine ⟨fun j => hXbN j, fun Y hY => ?_, fun b hb j => ?_⟩
    · obtain ⟨bX, bZ, hb⟩ := hXbsp Y hY
      exact ⟨bZ, by simpa using hb⟩
    · exact (hXbind Fin.elim0 b (by simpa using hb)).2 j

  have hccfg : (stableIdeal TT).FG := IsNoetherian.noetherian _
  have hPcc : (maximalIdeal O) • stableIdeal TT ≤ maximalIdeal O ^ 2 := by
    rw [Submodule.smul_le]
    intro r hr n hn
    rw [smul_eq_mul, pow_two]; exact Ideal.mul_mem_mul hr hn.1
  obtain ⟨c, f, hfN, hfsp, hfind⟩ := exists_ext_family (stableIdeal TT) (maximalIdeal O ^ 2) hPcc hccfg
    (Fin.elim0 : Fin 0 → O) (fun j => j.elim0) (fun _ _ j => j.elim0)
  have hfsp' : ∀ g ∈ stableIdeal TT, ∃ b : Fin c → O, g - ∑ i, b i * f i ∈ maximalIdeal O ^ 2 := by
    intro g hg
    obtain ⟨bX, bZ, hb⟩ := hfsp g hg
    exact ⟨bZ, by simpa [smul_eq_mul] using hb⟩
  have hCc : RationalCharts.IsInvariantCotangentBasis TT f := by
    refine ⟨fun i => hfN i, fun g hg => hfsp' g hg, fun b hb i => ?_⟩
    exact (hfind Fin.elim0 b (by simpa [smul_eq_mul] using hb)).2 i

  have hXf : ∀ j i, Xb j (f i) ∈ stableIdeal TT := by
    intro j i
    refine ⟨(hXbN j).2 (f i), fun Z hZ => ?_⟩
    have e1 : Z (Xb j (f i)) = ⁅Z, Xb j⁆ (f i) + Xb j (Z (f i)) := by
      rw [Derivation.commutator_apply]; ring
    rw [e1]
    exact Ideal.add_mem _ ((hfN i).2 _ (hinv Z hZ (Xb j) (hXbN j).1)) ((hXbN j).2 _)
  choose a ha using fun j i => hfsp' (Xb j (f i)) (hXf j i)
  refine ⟨s, c, Xb, f, a, hIi, hCc, ha, ?_⟩
  intro cv hcv ⟨N, hN⟩
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hcv
  haveI : Module.Finite O TT := Module.Finite.iff_fg.2 hfg
  obtain ⟨l, hl⟩ := exists_coord_form TT ((maximalIdeal O) • TT) le_rfl hfg Xb (fun j => (hXbN j).1)
    (fun b hb j => hIi.2.2 b hb j) j0
  let res : O → ResidueFieldAlgClosure O := fun x => algebraMap (ResidueField O) _ (residue O x)
  let Mc : Matrix (Fin c) (Fin c) (ResidueFieldAlgClosure O) :=
    Matrix.of (fun i l : Fin c => ∑ j, cv j * res (a j i l))
  have hMc : (∑ j, cv j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) = Mc := by
    ext i l; simp [Mc, Matrix.sum_apply, res]
  rw [hMc] at hN
  apply h s Xb (fun j => (hXbN j).1) (fun j => (hXbN j).2) cv
  · refine ⟨l, ?_⟩
    simp only [hl]
    simpa using hj0
  refine ⟨N, ?_⟩
  let fm : Fin c → maximalIdeal O := fun i => ⟨f i, (hfN i).1⟩
  let e : Fin c → ResidueFieldAlgClosure O ⊗[ResidueField O] CotangentSpace O :=
    fun i => (1 : ResidueFieldAlgClosure O) ⊗ₜ cotangentClass (fm i)
  have hsm : ∀ (r : ResidueField O) (x : ResidueFieldAlgClosure O ⊗[ResidueField O] CotangentSpace O),
      r • x = (algebraMap (ResidueField O) (ResidueFieldAlgClosure O) r) • x :=
    fun r x => (algebraMap_smul _ r x).symm
  have hop : ∀ i, (∑ j, cv j • (linearPart (Xb j) ((hXbN j).2)).baseChange
      (ResidueFieldAlgClosure O)) (e i) = ∑ l, Mc i l • e l := by
    intro i
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, e, LinearMap.baseChange_tmul]
    have hl' : ∀ j, linearPart (Xb j) ((hXbN j).2) (cotangentClass (fm i)) =
        ∑ l, residue O (a j i l) • cotangentClass (fm l) := fun j => cotangentClass_eq_sum fm (a j i) (ha j i)
    simp only [hl', TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum]
    simp only [hsm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    rfl
  have hle : stableCotangentBaseChange TT ≤ Submodule.span (ResidueFieldAlgClosure O) (Set.range e) := by
    rw [stableCotangentBaseChange, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hfsp' g hg
      have := cotangentClass_eq_sum fm b hb
      change (1 : ResidueFieldAlgClosure O) ⊗ₜ cotangentClass g ∈ _
      rw [this, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [TensorProduct.tmul_smul, hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => beta_reduce at *; rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => beta_reduce at *; rw [TensorProduct.tmul_smul, hsm]; exact Submodule.smul_mem _ _ hx
  exact fun z hz => pow_eq_zero_on_span _ e Mc hop N hN z (hle hz)

end SGblind

end Foliation.Statement.Restated
