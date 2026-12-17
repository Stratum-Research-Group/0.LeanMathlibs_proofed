import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodBasisChange

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section L6

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

def transversalSup (V : Derivation k O O) (Mo : Submodule O (Derivation k O O)) : Submodule O (Derivation k O O) :=
  Submodule.span O {V} ⊔ Mo

variable {w : O} {V : Derivation k O O} {Mo : Submodule O (Derivation k O O)}

theorem mem_transversalSup {X : Derivation k O O} : X ∈ transversalSup V Mo ↔ ∃ a : O, ∃ Z ∈ Mo, X = a • V + Z := by
  unfold transversalSup
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, z, hz, rfl⟩
  · rintro ⟨a, Z, hZ, rfl⟩
    exact ⟨a • V, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, Z, hZ, rfl⟩

theorem transversal_mem_transversalSup : V ∈ transversalSup V Mo := Submodule.mem_sup_left (Submodule.mem_span_singleton_self V)

theorem le_transversalSup : Mo ≤ transversalSup V Mo := le_sup_right

variable (hVw : V w = 1) (hMow : ∀ Z ∈ Mo, Z w = 0) (hVMo : ∀ Z ∈ Mo, ⁅V, Z⁆ ∈ Mo)
include hVw hMow

theorem transversalSup_apply_coordinate {a : O} {Z : Derivation k O O} (hZ : Z ∈ Mo) : (a • V + Z) w = a := by
  rw [Derivation.add_apply, Derivation.smul_apply, hVw, hMow Z hZ, smul_eq_mul, mul_one, add_zero]

theorem exists_isSingularDerivationIn_of_isSingularDerivationIn_transversalSup {X : Derivation k O O} (hX : IsSingularDerivationIn (transversalSup V Mo) X) :
    ∃ X' : Derivation k O O, IsSingularDerivationIn Mo X' ∧ X - X' ∈ maximalIdeal O • transversalSup V Mo := by
  obtain ⟨a, Z, hZ, rfl⟩ := mem_transversalSup.mp hX.1
  have ha : a ∈ maximalIdeal O := by
    have := hX.2 w; rwa [transversalSup_apply_coordinate hVw hMow hZ] at this
  refine ⟨Z, ⟨hZ, fun g => ?_⟩, ?_⟩
  · have h1 := hX.2 g
    have e : Z g = (a • V + Z) g - a * V g := by simp
    rw [e]; exact sub_mem h1 (Ideal.mul_mem_right _ _ ha)
  · simp only [add_sub_cancel_right]
    exact Submodule.smul_mem_smul ha transversal_mem_transversalSup

theorem mem_maximalIdeal_smul_of_mem_transversalSup {X : Derivation k O O} (hXMo : X ∈ Mo) (hX : X ∈ maximalIdeal O • transversalSup V Mo) :
    X ∈ maximalIdeal O • Mo := by
  unfold transversalSup at hX
  rw [Submodule.smul_sup, Submodule.mem_sup] at hX
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hX
  obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_span_singleton).mp hy1
  have hy2Mo : y2 ∈ Mo := Submodule.smul_le_right hy2
  have h0 : (b • V + y2) w = b := transversalSup_apply_coordinate hVw hMow hy2Mo
  rw [hMow _ hXMo] at h0
  rw [← h0, zero_smul, zero_add]; exact hy2

omit hVw hMow in
theorem isInvariantCotangentElt_transversalSup_iff {g : O} : IsInvariantCotangentElt (transversalSup V Mo) g ↔ IsInvariantCotangentElt Mo g ∧ V g ∈ maximalIdeal O := by
  constructor
  · intro h; exact ⟨⟨h.1, fun X hX => h.2 X (le_transversalSup hX)⟩, h.2 V transversal_mem_transversalSup⟩
  · rintro ⟨h, hV⟩
    refine ⟨h.1, fun X hX => ?_⟩
    obtain ⟨a, Z, hZ, rfl⟩ := mem_transversalSup.mp hX
    rw [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hV) (h.2 Z hZ)

omit hVw hMow in
include hVMo in

theorem isInvariantCotangentElt_transversalSup_apply (hinvMo : IsInvolutive Mo) {X : Derivation k O O} (hX : IsSingularDerivationIn Mo X)
    {g : O} (hg : IsInvariantCotangentElt Mo g) : IsInvariantCotangentElt (transversalSup V Mo) (X g) := by
  refine isInvariantCotangentElt_transversalSup_iff.mpr ⟨isInvariantCotangentElt_apply_of_isSingularDerivationIn Mo hinvMo hX hg, ?_⟩
  have e : V (X g) = X (V g) + ⁅V, X⁆ g := by rw [Derivation.commutator_apply]; ring
  rw [e]; exact add_mem (hX.2 _) (hg.2 _ (hVMo X hX.1))

omit hVw hMow in
include hVMo in
theorem transversalSup_involutive (hinvMo : IsInvolutive Mo) : IsInvolutive (transversalSup V Mo) := by
  have hZV : ∀ Z ∈ Mo, ∀ b : O, ⁅Z, b • V⁆ ∈ transversalSup V Mo := by
    intro Z hZ b
    rw [derivation_lie_smul_right, ← lie_skew]
    refine add_mem (Submodule.smul_mem _ _ (neg_mem (le_transversalSup (hVMo Z hZ)))) ?_
    exact Submodule.smul_mem _ _ transversal_mem_transversalSup
  intro X hX Y hY
  obtain ⟨a, Z, hZ, rfl⟩ := mem_transversalSup.mp hX
  obtain ⟨b, Z', hZ', rfl⟩ := mem_transversalSup.mp hY
  rw [add_lie, lie_add, lie_add]
  refine add_mem (add_mem ?_ ?_) (add_mem (hZV Z hZ b) (le_transversalSup (hinvMo Z hZ Z' hZ')))
  · rw [derivation_lie_smul_left, derivation_lie_smul_right, lie_self, smul_zero, zero_add]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ transversal_mem_transversalSup)) (Submodule.smul_mem _ _ transversal_mem_transversalSup)
  · rw [derivation_lie_smul_left]
    exact sub_mem (Submodule.smul_mem _ _ (le_transversalSup (hVMo Z' hZ'))) (Submodule.smul_mem _ _ transversal_mem_transversalSup)

end L6

section L6SG

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]
variable {w : O} {V : Derivation k O O} {Mo : Submodule O (Derivation k O O)}

theorem isSingularDerivationBasis_transversalSup_of_isSingularDerivationBasis (hVw : V w = 1) (hMow : ∀ Z ∈ Mo, Z w = 0) {s : ℕ} {X : Fin s → Derivation k O O}
    (hX : IsSingularDerivationBasis Mo X) : IsSingularDerivationBasis (transversalSup V Mo) X := by
  have hmm : maximalIdeal O • Mo ≤ maximalIdeal O • transversalSup V Mo := Submodule.smul_mono le_rfl le_transversalSup
  refine ⟨fun j => ⟨le_transversalSup (hX.1 j).1, (hX.1 j).2⟩, fun Y hY => ?_, fun b hb => ?_⟩
  · obtain ⟨Y', hY', hYY'⟩ := exists_isSingularDerivationIn_of_isSingularDerivationIn_transversalSup hVw hMow hY
    obtain ⟨b, hb⟩ := hX.2.1 Y' hY'
    refine ⟨b, ?_⟩
    have e : Y - ∑ j, b j • X j = (Y - Y') + (Y' - ∑ j, b j • X j) := by abel
    rw [e]; exact add_mem hYY' (hmm hb)
  · have hMo : ∑ j, b j • X j ∈ Mo := sum_mem fun j _ => Submodule.smul_mem _ _ (hX.1 j).1
    exact hX.2.2 b (mem_maximalIdeal_smul_of_mem_transversalSup hVw hMow hMo hb)

theorem exists_isSingularDerivationBasis_of_isSingularDerivationBasis_transversalSup (hVw : V w = 1) (hMow : ∀ Z ∈ Mo, Z w = 0) {s : ℕ} {X : Fin s → Derivation k O O}
    (hX : IsSingularDerivationBasis (transversalSup V Mo) X) :
    ∃ X' : Fin s → Derivation k O O, IsSingularDerivationBasis Mo X' ∧ ∀ j, X j - X' j ∈ maximalIdeal O • transversalSup V Mo := by
  choose X' hX' hXX' using fun j => exists_isSingularDerivationIn_of_isSingularDerivationIn_transversalSup hVw hMow (hX.1 j)
  have hmm : maximalIdeal O • Mo ≤ maximalIdeal O • transversalSup V Mo := Submodule.smul_mono le_rfl le_transversalSup
  have hdiff : ∀ b : Fin s → O, ∑ j, b j • X j - ∑ j, b j • X' j ∈ maximalIdeal O • transversalSup V Mo := by
    intro b
    have e : ∑ j, b j • X j - ∑ j, b j • X' j = ∑ j, b j • (X j - X' j) := by
      simp [smul_sub, Finset.sum_sub_distrib]
    rw [e]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (hXX' j)
  refine ⟨X', ⟨fun j => hX' j, fun Y hY => ?_, fun b hb => ?_⟩, hXX'⟩
  · obtain ⟨b, hb⟩ := hX.2.1 Y ⟨le_transversalSup hY.1, hY.2⟩
    refine ⟨b, mem_maximalIdeal_smul_of_mem_transversalSup hVw hMow ?_ ?_⟩
    · exact sub_mem hY.1 (sum_mem fun j _ => Submodule.smul_mem _ _ (hX' j).1)
    · have e : Y - ∑ j, b j • X' j = (Y - ∑ j, b j • X j) + (∑ j, b j • X j - ∑ j, b j • X' j) := by abel
      rw [e]; exact add_mem hb (hdiff b)
  · apply hX.2.2 b
    have e : ∑ j, b j • X j = (∑ j, b j • X j - ∑ j, b j • X' j) + ∑ j, b j • X' j := by abel
    rw [e]; exact add_mem (hdiff b) (hmm hb)

theorem isInvariantCotangentBasis_transversalSup_iff (h1 : ∀ g, IsInvariantCotangentElt Mo g → V g ∈ maximalIdeal O) {c : ℕ} {f : Fin c → O} :
    IsInvariantCotangentBasis (transversalSup V Mo) f ↔ IsInvariantCotangentBasis Mo f := by
  have hce : ∀ g, IsInvariantCotangentElt (transversalSup V Mo) g ↔ IsInvariantCotangentElt Mo g := fun g =>
    ⟨fun h => (isInvariantCotangentElt_transversalSup_iff.mp h).1, fun h => isInvariantCotangentElt_transversalSup_iff.mpr ⟨h, h1 g h⟩⟩
  unfold IsInvariantCotangentBasis
  simp only [hce]

theorem isUnit_of_not_mem_maximalIdeal_local {x : O} (h : x ∉ maximalIdeal O) : IsUnit x := by
  by_contra hx
  exact h ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hx))

theorem noNilpotent_transversalSup_of_extended_isInvariantCotangentBasis (hVMo : ∀ Z ∈ Mo, ⁅V, Z⁆ ∈ Mo) (hinvMo : IsInvolutive Mo) {s c : ℕ}
    {X : Fin s → Derivation k O O} (hXii : ∀ j, IsSingularDerivationIn Mo (X j)) {f : Fin c → O}
    (hf : IsInvariantCotangentBasis (transversalSup V Mo) f) {a : Fin s → Fin c → Fin c → O}
    (ha : ∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) {g0 : O} (hg0 : IsInvariantCotangentElt Mo g0)
    (hVg0 : IsUnit (V g0)) :
    ∃ aM : Fin s → Fin (c + 1) → Fin (c + 1) → O, IsInvariantCotangentBasis Mo (Fin.snoc f g0 : Fin (c + 1) → O) ∧
      (∀ j i, X j ((Fin.snoc f g0 : Fin (c + 1) → O) i) -
        ∑ l, aM j i l * (Fin.snoc f g0 : Fin (c + 1) → O) l ∈ maximalIdeal O ^ 2) ∧
      ∀ cv : Fin s → AlgebraicClosure (ResidueField O),
        (IsNilpotent (∑ j, cv j • Matrix.of fun i l : Fin (c + 1) =>
            algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (aM j i l))) ↔
          IsNilpotent (∑ j, cv j • Matrix.of fun i l : Fin c =>
            algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) := by
  set fM : Fin (c + 1) → O := Fin.snoc f g0 with hfM
  have hfM_cs : ∀ i : Fin c, fM (Fin.castSucc i) = f i := fun i => by simp [hfM]
  have hfM_last : fM (Fin.last c) = g0 := by simp [hfM]
  obtain ⟨u, hu⟩ := hVg0
  have hfMo : ∀ i, IsInvariantCotangentElt Mo (f i) := fun i => (isInvariantCotangentElt_transversalSup_iff.mp (hf.1 i)).1
  have hfV : ∀ i, V (f i) ∈ maximalIdeal O := fun i => (isInvariantCotangentElt_transversalSup_iff.mp (hf.1 i)).2

  have hbasis : IsInvariantCotangentBasis Mo fM := by
    refine ⟨fun i => ?_, fun g hg => ?_, fun bM hbM => ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [hfM_last]; exact hg0
      · rw [hfM_cs]; exact hfMo i'
    · let t : O := V g * ↑u⁻¹
      have ht : t * V g0 = V g := by rw [← hu]; simp [t, mul_assoc]
      have hcc : IsInvariantCotangentElt (transversalSup V Mo) (g - t * g0) := by
        refine isInvariantCotangentElt_transversalSup_iff.mpr ⟨⟨sub_mem hg.1 (Ideal.mul_mem_left _ _ hg0.1), fun Z hZ => ?_⟩, ?_⟩
        · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact sub_mem (hg.2 Z hZ) (add_mem (Ideal.mul_mem_left _ _ (hg0.2 Z hZ)) (Ideal.mul_mem_right _ _ hg0.1))
        · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ht]
          have : V g - (V g + g0 * V t) = -(g0 * V t) := by ring
          rw [this]; exact neg_mem (Ideal.mul_mem_right _ _ hg0.1)
      obtain ⟨b, hb⟩ := hf.2.1 _ hcc
      refine ⟨Fin.snoc b t, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hfM_cs, hfM_last]
      have e : g - (∑ i, b i * f i + t * g0) = g - t * g0 - ∑ i, b i * f i := by ring
      rw [e]; exact hb
    · rw [Fin.sum_univ_castSucc] at hbM
      simp only [hfM_cs, hfM_last] at hbM
      set t := bM (Fin.last c)
      have hV1 : V (∑ i : Fin c, bM (Fin.castSucc i) * f i + t * g0) ∈ maximalIdeal O :=
        derivation_mem_maximalIdeal_of_mem_sq V hbM
      have hV2 : V (∑ i : Fin c, bM (Fin.castSucc i) * f i) ∈ maximalIdeal O := by
        rw [map_sum]
        refine sum_mem fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (Ideal.mul_mem_left _ _ (hfV i)) (Ideal.mul_mem_right _ _ (hf.1 i).1)
      have hV3 : t * V g0 ∈ maximalIdeal O := by
        have h := sub_mem hV1 hV2
        rw [map_add, add_sub_cancel_left, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
        have h' := sub_mem h (Ideal.mul_mem_right (V t) _ hg0.1)
        rwa [add_sub_cancel_right] at h'
      have htm : t ∈ maximalIdeal O := by
        have : t = t * V g0 * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact Ideal.mul_mem_right _ _ hV3
      have hrest : ∑ i : Fin c, bM (Fin.castSucc i) * f i ∈ maximalIdeal O ^ 2 := by
        have h2 : t * g0 ∈ maximalIdeal O ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul htm hg0.1
        have := sub_mem hbM h2
        rwa [add_sub_cancel_right] at this
      have hb := hf.2.2 _ hrest
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · exact htm
      · exact hb i'

  choose q hq using fun j => hf.2.1 _ (isInvariantCotangentElt_transversalSup_apply hVMo hinvMo (hXii j) hg0)
  let row : Fin s → Fin (c + 1) → Fin c → O := fun j i => Fin.lastCases (motive := fun _ => Fin c → O) (q j)
    (fun i' => a j i') i
  let aM : Fin s → Fin (c + 1) → Fin (c + 1) → O := fun j i l => (Fin.snoc (row j i) 0 : Fin (c + 1) → O) l
  refine ⟨aM, hbasis, fun j i => ?_, fun cv => ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [aM, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, hfM_cs]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [row, Fin.lastCases_last, hfM_last]; exact hq j
    · simp only [row, Fin.lastCases_castSucc, hfM_cs]; exact ha j i'
  · let φ := algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))
    let Ab : Fin s → Matrix (Fin c) (Fin c) (AlgebraicClosure (ResidueField O)) :=
      fun j => Matrix.of fun i l => φ (residue O (a j i l))
    let AMb : Fin s → Matrix (Fin (c + 1)) (Fin (c + 1)) (AlgebraicClosure (ResidueField O)) :=
      fun j => Matrix.of fun i l => φ (residue O (aM j i l))
    let P : Matrix (Fin c) (Fin (c + 1)) (AlgebraicClosure (ResidueField O)) :=
      Matrix.of fun i l => if l = Fin.castSucc i then 1 else 0
    let R : Matrix (Fin (c + 1)) (Fin c) (AlgebraicClosure (ResidueField O)) :=
      Matrix.of fun l i => if l = Fin.castSucc i then 1 else 0
    have hne : ∀ j : Fin c, ¬ (Fin.last c = Fin.castSucc j) := fun j h => Fin.castSucc_ne_last j h.symm
    have hlast0 : ∀ j i, AMb j i (Fin.last c) = 0 := by intro j i; simp [AMb, aM]
    have hcs : ∀ j i l, AMb j (Fin.castSucc i) (Fin.castSucc l) = Ab j i l := by
      intro j i l; simp [AMb, aM, Ab, row]
    have hPR : P * R = 1 := by
      ext i i2
      simp only [P, R, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.castSucc_inj,
        hne, if_false, mul_zero, add_zero, mul_ite, mul_one, Matrix.one_apply]
      simp [Finset.sum_ite_eq, eq_comm]
    have hint : ∀ j, Ab j * P = P * AMb j := by
      intro j; ext i l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp [P, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast0, hne]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_castSucc, hcs, Fin.castSucc_inj,
          Fin.castSucc_ne_last]
    have hQ : ∀ j, AMb j = (AMb j * R) * P := by
      intro j; ext i l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp [P, R, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast0, hne]
      · simp [P, R, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast0, Fin.castSucc_inj,
          Fin.castSucc_ne_last]
    let M' := ∑ j, cv j • Ab j
    let M := ∑ j, cv j • AMb j
    have hint' : M' * P = P * M := by
      simp only [M', M, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hint]
    have hQ' : M = (M * R) * P := by
      simp only [M, Matrix.sum_mul, Matrix.smul_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [← hQ j]
    exact isNilpotent_iff_of_intertwine hPR hint' hQ'

end L6SG

theorem isStronglyGood_transversalSup_iff : StronglyGoodIffAfterTransversalDerivation.{u,v} := by
  intro k _ O _ _ _ _ _ w V Mo ι _ Y hVw hinvMo hYw hVY
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  let Yc : ι → Derivation k O O := fun j => (Y j : Derivation k O O)
  have hMo : Submodule.span O (Set.range Yc) = Mo := by
    have := congrArg (Submodule.map Mo.subtype) Y.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this
  have hMow : ∀ Z ∈ Mo, Z w = 0 := by
    intro Z hZ
    rw [← hMo] at hZ
    induction hZ using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hYw j
    | zero => simp
    | add x y _ _ hx hy => rw [Derivation.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [Derivation.smul_apply, hx, smul_zero]
  have hVMo : ∀ Z ∈ Mo, ⁅V, Z⁆ ∈ Mo := by
    intro Z hZ
    rw [← hMo] at hZ ⊢
    induction hZ using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; rw [hVY j]; exact zero_mem _
    | zero => rw [lie_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul r x hx' hx =>
      rw [derivation_lie_smul_right]
      exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx')
  have hinvTT := transversalSup_involutive hVMo hinvMo

  let g : Option ι → Derivation k O O := fun o => o.elim V Yc
  have hli : LinearIndependent O g := by
    refine Fintype.linearIndependent_iff.mpr fun cc hcc => ?_
    rw [Fintype.sum_option] at hcc
    have hnone : cc none = 0 := by
      have := congrArg (fun D : Derivation k O O => D w) hcc
      have hs : (∑ i, cc (some i) • (Y i : Derivation k O O)) w = 0 :=
        hMow _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Y i).2)
      simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.zero_apply] at this
      simpa [g, Yc, hVw, hs] using this
    rw [hnone, zero_smul, zero_add] at hcc
    have hsome : ∑ j, cc (some j) • Y j = 0 := by
      apply Subtype.ext
      simpa [g, Yc] using hcc
    have hY0 := (Fintype.linearIndependent_iff.mp Y.linearIndependent) _ hsome
    intro o
    cases o with
    | none => exact hnone
    | some j => exact hY0 j
  have hspan : Submodule.span O (Set.range g) = transversalSup V Mo := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact transversal_mem_transversalSup
      | some j => exact le_transversalSup (Y j).2
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨none, rfl⟩
      · rw [← hMo]
        exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨some j, rfl⟩)
  let BT : Module.Basis (Option ι) O (transversalSup V Mo) := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hfree : Module.Free O (transversalSup V Mo) := Module.Free.of_basis BT
  have hfin : Module.Finite O (transversalSup V Mo) := Module.Finite.of_basis BT

  have hSG : IsStronglyGood (transversalSup V Mo) ↔ IsStronglyGood Mo := by
    constructor
    · rintro ⟨s, c, X, f, a, hX, hf, ha, hN⟩
      obtain ⟨X', hX', hXX'⟩ := exists_isSingularDerivationBasis_of_isSingularDerivationBasis_transversalSup hVw hMow hX
      have ha' : ∀ j i, X' j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2 := by
        intro j
        have h0 : IsActionMatrix f (X j) (Matrix.of (a j)) := fun i => by simpa using ha j i
        have h1 := isActionMatrix_congr (transversalSup V Mo) hf.1 h0 (Y' := X' j) (by
          have := neg_mem (hXX' j); rwa [neg_sub] at this)
        intro i; simpa using h1 i
      by_cases hcase : ∃ g0, IsInvariantCotangentElt Mo g0 ∧ V g0 ∉ maximalIdeal O
      · obtain ⟨g0, hg0, hVg0⟩ := hcase
        obtain ⟨aM, hfM, haM, hiff⟩ :=
          noNilpotent_transversalSup_of_extended_isInvariantCotangentBasis hVMo hinvMo (fun j => hX'.1 j) hf ha' hg0 (isUnit_of_not_mem_maximalIdeal_local hVg0)
        exact ⟨s, c + 1, X', _, aM, hX', hfM, haM, fun cv hcv hnil => hN cv hcv ((hiff cv).mp hnil)⟩
      · push Not at hcase
        exact ⟨s, c, X', f, a, hX', (isInvariantCotangentBasis_transversalSup_iff hcase).mp hf, ha', hN⟩
    · intro hSGMo
      obtain ⟨s, c, X, f, a, hX, hf, ha, hN⟩ := hSGMo
      have hXT := isSingularDerivationBasis_transversalSup_of_isSingularDerivationBasis hVw hMow hX
      by_cases hcase : ∃ g0, IsInvariantCotangentElt Mo g0 ∧ V g0 ∉ maximalIdeal O
      · obtain ⟨g0, hg0, hVg0⟩ := hcase
        obtain ⟨c', f', hf'⟩ := exists_isInvariantCotangentBasis (transversalSup V Mo)
        choose a' ha' using fun j => exists_isActionMatrix hinvTT hf' (hXT.1 j)
        obtain ⟨aM, hfM, haM, hiff⟩ :=
          noNilpotent_transversalSup_of_extended_isInvariantCotangentBasis (a := fun j i l => a' j i l) hVMo hinvMo (fun j => hX.1 j) hf' (fun j i => ha' j i) hg0
            (isUnit_of_not_mem_maximalIdeal_local hVg0)
        have hnn := isStronglyGood_forall_bases ⟨s, c, X, f, a, hX, hf, ha, hN⟩ hX hfM haM
        exact ⟨s, c', X, f', fun j i l => a' j i l, hXT, hf', fun j i => ha' j i,
          fun cv hcv hnil => hnn cv hcv ((hiff cv).mpr hnil)⟩
      · push Not at hcase
        exact ⟨s, c, X, f, a, hXT, (isInvariantCotangentBasis_transversalSup_iff hcase).mpr hf, ha, hN⟩
  refine ⟨hfree, hfin, hinvTT, fun X hX => exists_isSingularDerivationIn_of_isSingularDerivationIn_transversalSup hVw hMow hX,
    fun X hX => ⟨le_transversalSup hX.1, hX.2⟩, fun X hXMo hX => mem_maximalIdeal_smul_of_mem_transversalSup hVw hMow hXMo hX,
    fun f hf => (isInvariantCotangentElt_transversalSup_iff.mp hf).1, fun X f hX hf => isInvariantCotangentElt_apply_of_isSingularDerivationIn _ hinvTT hX hf,
    fun X f hX hf => isInvariantCotangentElt_transversalSup_apply hVMo hinvMo hX hf, hSG⟩

end Foliation.AllRanks.Local.GoodLocus
