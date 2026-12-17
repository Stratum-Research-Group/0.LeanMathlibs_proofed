import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogCoordinateExponents
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant.LogCoordinateCone
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {n : ℕ} (xs : Finset (Fin n)) {s k : ℕ} (q : Fin s → (Fin n → ℤ) × ℤ) (w : Fin k → (Fin n → ℤ) × ℤ)

def intCombination {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (uv : (Fin s → ℤ) × (Fin k → ℤ)) : M :=
  ∑ l, uv.1 l • q l + ∑ m, uv.2 m • w m

theorem restrictExponent_intCombination (uv : (Fin s → ℤ) × (Fin k → ℤ)) :
    restrictExponent xs (intCombination q w uv) = intCombination (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m)) uv := by
  simp only [intCombination, map_add, map_sum, map_zsmul]

theorem isSupportedOnLogCoords_intCombination (hq : ∀ l, IsSupportedOnLogCoords xs (q l)) (hw : ∀ m, IsSupportedOnLogCoords xs (w m)) (uv : (Fin s → ℤ) × (Fin k → ℤ)) :
    IsSupportedOnLogCoords xs (intCombination q w uv) :=
  isSupportedOnLogCoords_add xs (isSupportedOnLogCoords_sum xs _ _ fun l _ => isSupportedOnLogCoords_smul xs _ (hq l)) (isSupportedOnLogCoords_sum xs _ _ fun m _ => isSupportedOnLogCoords_smul xs _ (hw m))

theorem intCombination_add {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (a b : (Fin s → ℤ) × (Fin k → ℤ)) :
    intCombination q w (a + b) = intCombination q w a + intCombination q w b := by
  simp only [intCombination, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem intCombination_smul {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (N : ℤ)
    (a : (Fin s → ℤ) × (Fin k → ℤ)) : intCombination q w (N • a) = N • intCombination q w a := by
  simp only [intCombination, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]

def coneSubmonoid {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) : AddSubmonoid M where
  carrier := {y | ∃ uv : (Fin s → ℤ) × (Fin k → ℤ), (∀ l, 0 ≤ uv.1 l) ∧ y = intCombination q w uv}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun l => add_nonneg (ha l) (hb l), (intCombination_add q w a b).symm⟩
  zero_mem' := ⟨0, fun _ => le_refl _, by simp [intCombination]⟩

theorem mem_coneSubmonoid_iff {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (y : M) :
    y ∈ coneSubmonoid q w ↔ ∃ (u : Fin s → ℕ) (v : Fin k → ℤ), y = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m := by
  constructor
  · rintro ⟨uv, h0, rfl⟩
    refine ⟨fun l => (uv.1 l).toNat, uv.2, ?_⟩
    simp only [intCombination, Int.toNat_of_nonneg (h0 _)]
  · rintro ⟨u, v, rfl⟩
    exact ⟨(fun l => (u l : ℤ), v), fun l => Int.natCast_nonneg _, rfl⟩

theorem restrictExponent_mem_coneSubmonoid {z : (Fin n → ℤ) × ℤ} (h : z ∈ coneSubmonoid q w) :
    restrictExponent xs z ∈ coneSubmonoid (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m)) := by
  obtain ⟨uv, h0, rfl⟩ := h
  exact ⟨uv, h0, restrictExponent_intCombination xs q w uv⟩

variable (hq : ∀ l, IsSupportedOnLogCoords xs (q l)) (hw : ∀ m, IsSupportedOnLogCoords xs (w m))
  (hbas : ∀ z, IsSupportedOnLogCoords xs z → ∃! uv : (Fin s → ℤ) × (Fin k → ℤ), z = intCombination q w uv)
include hq hw hbas

theorem existsUnique_intCombination_restrictExponent (y : Fin (xs.card + 1) → ℤ) :
    ∃! uv : (Fin s → ℤ) × (Fin k → ℤ), y = intCombination (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m)) uv := by
  obtain ⟨uv, huv, -⟩ := hbas _ (isSupportedOnLogCoords_extendExponent xs y)
  refine ⟨uv, ?_, fun uv' h' => ?_⟩
  · show y = _
    rw [← restrictExponent_intCombination, ← huv, restrictExponent_extendExponent]
  · have e : intCombination q w uv' = intCombination q w uv := eq_of_restrictExponent_eq xs (isSupportedOnLogCoords_intCombination xs q w hq hw _) (isSupportedOnLogCoords_intCombination xs q w hq hw _)
      (by rw [restrictExponent_intCombination, restrictExponent_intCombination, ← h', ← restrictExponent_intCombination, ← huv, restrictExponent_extendExponent])
    obtain ⟨uv0, -, hu⟩ := hbas _ (isSupportedOnLogCoords_intCombination xs q w hq hw uv)
    rw [hu uv' e.symm, hu uv rfl]

theorem mem_coneSubmonoid_of_nsmul_mem (y : Fin (xs.card + 1) → ℤ) (N : ℕ) (hN : 0 < N)
    (h : N • y ∈ coneSubmonoid (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m))) :
    y ∈ coneSubmonoid (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m)) := by
  obtain ⟨uv, huv, -⟩ := existsUnique_intCombination_restrictExponent xs q w hq hw hbas y
  obtain ⟨uv', h0, h'⟩ := h
  obtain ⟨u0, -, hu⟩ := existsUnique_intCombination_restrictExponent xs q w hq hw hbas (N • y)
  have e1 := hu uv' h'
  have e2 := hu ((N : ℤ) • uv) (by show N • y = _; rw [intCombination_smul, ← huv, natCast_zsmul])
  refine ⟨uv, fun l => ?_, huv⟩
  have := congrFun (congrArg Prod.fst (e2.trans e1.symm)) l
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
  have h1 := h0 l
  rw [← this] at h1
  by_contra hc
  push Not at hc
  nlinarith [show (0 : ℤ) < N from by exact_mod_cast hN]

end


section
variable {n : ℕ} (xs : Finset (Fin n)) {s k : ℕ}

theorem intCombination_sub {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (a b : (Fin s → ℤ) × (Fin k → ℤ)) :
    intCombination q w (a - b) = intCombination q w a - intCombination q w b := by
  rw [sub_eq_add_neg, intCombination_add, show -b = (-1 : ℤ) • b by simp, intCombination_smul, neg_one_zsmul, ← sub_eq_add_neg]

theorem cone_generator_mem_coneSubmonoid {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (l : Fin s) : q l ∈ coneSubmonoid q w :=
  ⟨(Pi.single l 1, 0), fun l' => by by_cases h : l' = l <;> simp [h], by simp [intCombination, Pi.single_apply]⟩

theorem zsmul_lattice_generator_mem_coneSubmonoid {M : Type*} [AddCommGroup M] (q : Fin s → M) (w : Fin k → M) (m : Fin k) (z : ℤ) :
    z • w m ∈ coneSubmonoid q w :=
  ⟨(0, Pi.single m z), fun _ => le_refl _, by simp [intCombination, Pi.single_apply]⟩

theorem coneSubmonoid_fg {M : Type*} [AddCommGroup M] [DecidableEq M] (q : Fin s → M) (w : Fin k → M) :
    (coneSubmonoid q w).FG := by
  classical
  let G := Finset.univ.image q ∪ Finset.univ.image w ∪ Finset.univ.image (fun m => -w m)
  refine (AddSubmonoid.fg_iff _).2 ⟨↑G, le_antisymm ?_ ?_, G.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro y hy
    simp only [G, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
      Set.mem_range] at hy
    rcases hy with (⟨l, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩
    · exact cone_generator_mem_coneSubmonoid q w l
    · simpa using zsmul_lattice_generator_mem_coneSubmonoid q w m 1
    · simpa using zsmul_lattice_generator_mem_coneSubmonoid q w m (-1)
  · rintro _ ⟨uv, h0, rfl⟩
    refine AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ fun l _ => ?_) (AddSubmonoid.sum_mem _ fun m _ => ?_)
    · rw [← Int.toNat_of_nonneg (h0 l), natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp [G])) _
    · rcases le_or_gt 0 (uv.2 m) with h | h
      · rw [← Int.toNat_of_nonneg h, natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp [G])) _
      · have e : uv.2 m • w m = ((-uv.2 m).toNat : ℤ) • (-w m) := by
          rw [Int.toNat_of_nonneg (by linarith), neg_smul_neg]
        rw [e, natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp [G])) _

theorem restrictExponent_single_logCoord (j : Fin xs.card) :
    restrictExponent xs (Pi.single (logCoord xs j) 1, 0) = Fin.append (Pi.single j 1 : Fin xs.card → ℤ) 0 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [restrictExponent_castAdd, Fin.append_left]
    simp only [Pi.single_apply, (logCoord_injective xs).eq_iff]
  · rw [restrictExponent_natAdd, Fin.append_right]; rfl

theorem append_zero_eq_sum_toNat_smul (z : Fin xs.card → ℤ) (hz : ∀ j, 0 ≤ z j) :
    Fin.append z (0 : Fin 1 → ℤ) = ∑ j, (z j).toNat • Fin.append (Pi.single j 1 : Fin xs.card → ℤ) 0 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Fin.append_left, Pi.single_apply, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Int.toNat_of_nonneg (hz a)]
  · simp [Fin.append_right]

variable (q : Fin s → (Fin n → ℤ) × ℤ) (w : Fin k → (Fin n → ℤ) × ℤ)

theorem append_zero_mem_coneSubmonoid_of_mem_nonnegOrthant (hunit : ∀ i ∈ xs, ((Pi.single i 1 : Fin n → ℤ), (0 : ℤ)) ∈ coneSubmonoid q w) (z : Fin xs.card → ℤ)
    (hz : z ∈ nonnegOrthant xs.card) :
    Fin.append z 0 ∈ coneSubmonoid (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m)) := by
  rw [append_zero_eq_sum_toNat_smul xs z hz]
  refine AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ ?_ _
  rw [← restrictExponent_single_logCoord]
  exact restrictExponent_mem_coneSubmonoid xs q w (hunit _ (logCoord_mem xs j))

theorem isToric_coneSubmonoid_restrictExponent (hq : ∀ l, IsSupportedOnLogCoords xs (q l)) (hw : ∀ m, IsSupportedOnLogCoords xs (w m))
    (hbas : ∀ z, IsSupportedOnLogCoords xs z → ∃! uv : (Fin s → ℤ) × (Fin k → ℤ), z = intCombination q w uv) :
    IsToric (coneSubmonoid (fun l => restrictExponent xs (q l)) (fun m => restrictExponent xs (w m))) := by
  classical
  refine ⟨coneSubmonoid_fg _ _, fun y N hN h => mem_coneSubmonoid_of_nsmul_mem xs q w hq hw hbas y N hN h, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨uv, huv, -⟩ := existsUnique_intCombination_restrictExponent xs q w hq hw hbas y
  rw [huv]
  refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun l _ => ?_) (AddSubgroup.sum_mem _ fun m _ => ?_)
  · exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (cone_generator_mem_coneSubmonoid _ _ l)) _
  · exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simpa using zsmul_lattice_generator_mem_coneSubmonoid _ _ m 1)) _

theorem isInterior_intCombination_of_one_le {r : ℕ} (qq : Fin s → Fin r → ℤ) (ww : Fin k → Fin r → ℤ) (a : Fin s → ℕ) (v : Fin k → ℤ)
    (ha : ∀ l, 1 ≤ a l) : IsInterior (coneSubmonoid qq ww) (intCombination qq ww ((fun l => (a l : ℤ)), v)) := by
  refine ⟨⟨_, fun l => Int.natCast_nonneg _, rfl⟩, ?_⟩
  rintro _ ⟨uv, h0, rfl⟩
  refine ⟨∑ l, (uv.1 l).toNat, ⟨((∑ l, (uv.1 l).toNat : ℕ) : ℤ) • ((fun l => (a l : ℤ)), v) - uv, fun l => ?_, ?_⟩⟩
  · have h1 : uv.1 l ≤ ((∑ l, (uv.1 l).toNat : ℕ) : ℤ) := by
      rw [← Int.toNat_of_nonneg (h0 l)]
      exact_mod_cast Finset.single_le_sum (f := fun l => (uv.1 l).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    have h2 : (1 : ℤ) ≤ a l := by exact_mod_cast ha l
    simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    nlinarith [Int.natCast_nonneg (∑ l, (uv.1 l).toNat)]
  · rw [intCombination_sub, intCombination_smul, natCast_zsmul]

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant.LogCoordinateCone
