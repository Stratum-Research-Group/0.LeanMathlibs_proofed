import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ D : Type u} [CommRing Λ] [CommRing D] [IsDomain D] [Algebra Λ D] {n : ℕ}
  (𝒟 : (Fin n → ℤ) → Submodule Λ D)

structure IsWeakGrading : Prop where
  one : (1 : D) ∈ 𝒟 0
  mul : ∀ {a b : D} {l m : Fin n → ℤ}, a ∈ 𝒟 l → b ∈ 𝒟 m → a * b ∈ 𝒟 (l + m)
  top : ∀ a : D, a ∈ ⨆ l, 𝒟 l
  ind : ∀ (s : Finset (Fin n → ℤ)) (M : Fin n → ℤ) (c : (Fin n → ℤ) → D), (∀ l ∈ s, c l ∈ 𝒟 (l + M)) →
    ∑ l ∈ s, c l = 0 → ∀ l ∈ s, c l = 0

variable {𝒟}

theorem IsWeakGrading.prod_mem (h : IsWeakGrading 𝒟) {α : Type*} (t : Finset α) (f : α → D) (d : α → Fin n → ℤ)
    (hf : ∀ i ∈ t, f i ∈ 𝒟 (d i)) : ∏ i ∈ t, f i ∈ 𝒟 (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.mul (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem mem_of_mem_of_eq {a : D} {l l' : Fin n → ℤ} (h : a ∈ 𝒟 l) (e : l = l') : a ∈ 𝒟 l' := e ▸ h

variable (𝒟)

def homogeneousFractions (l : Fin n → ℤ) : Set (FractionRing D) :=
  {x | ∃ (m : Fin n → ℤ) (a b : D), a ∈ 𝒟 (l + m) ∧ b ∈ 𝒟 m ∧ b ≠ 0 ∧
    x = algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b}

variable {𝒟}

theorem algebraMap_ne_zero {b : D} (hb : b ≠ 0) : algebraMap D (FractionRing D) b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).mpr hb

theorem algebraMap_mem_homogeneousFractions (h : IsWeakGrading 𝒟) {a : D} {l : Fin n → ℤ} (ha : a ∈ 𝒟 l) :
    algebraMap D (FractionRing D) a ∈ homogeneousFractions 𝒟 l :=
  ⟨0, a, 1, by simpa using ha, h.one, one_ne_zero, by simp⟩

theorem zero_mem_homogeneousFractions (h : IsWeakGrading 𝒟) (l : Fin n → ℤ) : (0 : FractionRing D) ∈ homogeneousFractions 𝒟 l := by
  simpa using algebraMap_mem_homogeneousFractions h (zero_mem (𝒟 l))

theorem add_mem_homogeneousFractions (h : IsWeakGrading 𝒟) {l : Fin n → ℤ} {x y : FractionRing D} (hx : x ∈ homogeneousFractions 𝒟 l) (hy : y ∈ homogeneousFractions 𝒟 l) :
    x + y ∈ homogeneousFractions 𝒟 l := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨m', a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨m + m', a * b' + b * a', b * b', add_mem (mem_of_mem_of_eq (h.mul ha hb') (by abel))
    (mem_of_mem_of_eq (h.mul hb ha') (by abel)), h.mul hb hb', mul_ne_zero hb0 hb0', ?_⟩
  rw [div_add_div _ _ (algebraMap_ne_zero hb0) (algebraMap_ne_zero hb0')]
  simp

theorem smul_mem_homogeneousFractions {l : Fin n → ℤ} (c : Λ)
    {x : FractionRing D} (hx : x ∈ homogeneousFractions 𝒟 l) : c • x ∈ homogeneousFractions 𝒟 l := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  refine ⟨m, c • a, b, Submodule.smul_mem _ c ha, hb, hb0, ?_⟩
  rw [Algebra.smul_def c a, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_div_assoc]

variable (𝒟) in
def homogeneousFractionSubmodule (h : IsWeakGrading 𝒟) (l : Fin n → ℤ) : Submodule Λ (FractionRing D) where
  carrier := homogeneousFractions 𝒟 l
  zero_mem' := zero_mem_homogeneousFractions h l
  add_mem' := add_mem_homogeneousFractions h
  smul_mem' := smul_mem_homogeneousFractions

theorem mul_mem_homogeneousFractions (h : IsWeakGrading 𝒟) {l l' : Fin n → ℤ} {x y : FractionRing D} (hx : x ∈ homogeneousFractions 𝒟 l)
    (hy : y ∈ homogeneousFractions 𝒟 l') : x * y ∈ homogeneousFractions 𝒟 (l + l') := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨m', a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨m + m', a * a', b * b', mem_of_mem_of_eq (h.mul ha ha') (by abel), h.mul hb hb', mul_ne_zero hb0 hb0', ?_⟩
  rw [div_mul_div_comm]
  simp

theorem inv_mem_homogeneousFractions (h : IsWeakGrading 𝒟) {l : Fin n → ℤ} {x : FractionRing D} (hx : x ∈ homogeneousFractions 𝒟 l) :
    x⁻¹ ∈ homogeneousFractions 𝒟 (-l) := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · subst ha0; simpa using zero_mem_homogeneousFractions h (-l)
  · exact ⟨l + m, b, a, mem_of_mem_of_eq hb (by abel), ha, ha0, by rw [inv_div]⟩

theorem eq_zero_of_sum_homogeneousFractions_eq_zero (h : IsWeakGrading 𝒟) (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → FractionRing D)
    (hc : ∀ l ∈ s, c l ∈ homogeneousFractions 𝒟 l) (h0 : ∑ l ∈ s, c l = 0) : ∀ l ∈ s, c l = 0 := by
  classical
  choose! m a b ha hb hb0 hx using hc
  have hB0 : algebraMap D (FractionRing D) (∏ l ∈ s, b l) ≠ 0 :=
    algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl => hb0 l hl)
  let e : (Fin n → ℤ) → D := fun l => a l * ∏ l' ∈ s.erase l, b l'
  have he : ∀ l ∈ s, e l ∈ 𝒟 (l + ∑ l ∈ s, m l) := fun l hl =>
    mem_of_mem_of_eq (h.mul (ha l hl) (h.prod_mem (s.erase l) b m (fun i hi => hb i (Finset.mem_of_mem_erase hi))))
      (by rw [add_assoc, Finset.add_sum_erase s m hl])
  have hce : ∀ l ∈ s, algebraMap D (FractionRing D) (e l) =
      c l * algebraMap D (FractionRing D) (∏ l ∈ s, b l) := by
    intro l hl
    rw [hx l hl, ← Finset.mul_prod_erase s b hl, map_mul, map_mul]
    have := algebraMap_ne_zero (hb0 l hl)
    field_simp
  have hsum : ∑ l ∈ s, e l = 0 := by
    apply IsFractionRing.injective D (FractionRing D)
    rw [map_sum, map_zero, Finset.sum_congr rfl hce, ← Finset.sum_mul, h0, zero_mul]
  intro l hl
  have h1 := h.ind s _ e he hsum l hl
  have h2 := hce l hl
  rw [h1, map_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_right hB0

theorem iSupIndep_homogeneousFractionSubmodule (h : IsWeakGrading 𝒟) : iSupIndep (homogeneousFractionSubmodule 𝒟 h) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
  have hz := eq_zero_of_sum_homogeneousFractions_eq_zero h v.support (fun i => ((v i : homogeneousFractionSubmodule 𝒟 h i) : FractionRing D)) (fun i _ => (v i).2)
    (by simpa [DFinsupp.sum] using hv)
  ext i
  by_cases hi : i ∈ v.support
  · simpa using hz i hi
  · simp [DFinsupp.notMem_support_iff.mp hi]

theorem algebraMap_mem_iSup_homogeneousFractionSubmodule (h : IsWeakGrading 𝒟) (a : D) : algebraMap D (FractionRing D) a ∈ ⨆ l, homogeneousFractionSubmodule 𝒟 h l := by
  refine Submodule.iSup_induction 𝒟 (motive := fun a => algebraMap D (FractionRing D) a ∈ ⨆ l, homogeneousFractionSubmodule 𝒟 h l)
    (h.top a) ?_ ?_ ?_
  · intro l d hd; exact Submodule.mem_iSup_of_mem l (algebraMap_mem_homogeneousFractions h hd)
  · simp
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

variable (𝒟) in
noncomputable def fractionGrading (h : IsWeakGrading 𝒟) : TorusGrading Λ (FractionRing D) n where
  pc := homogeneousFractionSubmodule 𝒟 h
  one := by
    have := algebraMap_mem_homogeneousFractions h h.one
    rw [map_one] at this
    exact this
  mul := fun _ _ _ _ hx hy => mul_mem_homogeneousFractions h hx hy
  inv := fun _ _ hx => inv_mem_homogeneousFractions h hx
  indep := iSupIndep_homogeneousFractionSubmodule h
  frac := fun x => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    exact ⟨_, algebraMap_mem_iSup_homogeneousFractionSubmodule h a, _, algebraMap_mem_iSup_homogeneousFractionSubmodule h b, algebraMap_ne_zero (nonZeroDivisors.ne_zero hb), rfl⟩

theorem fractionGrading_piece (h : IsWeakGrading 𝒟) (l : Fin n → ℤ) : (fractionGrading 𝒟 h).pc l = homogeneousFractionSubmodule 𝒟 h l := rfl

theorem algebraMap_mem_fractionGrading_piece (h : IsWeakGrading 𝒟) {a : D} {l : Fin n → ℤ} (ha : a ∈ 𝒟 l) :
    algebraMap D (FractionRing D) a ∈ (fractionGrading 𝒟 h).pc l := algebraMap_mem_homogeneousFractions h ha

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
