import Desingularization.WeakFactorization.Fans.Cobordism.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {d m : ℕ}

@[simp] theorem toRatVec_apply (v : Fin d → ℤ) (i : Fin d) : toRatVec v i = (v i : ℚ) := rfl

theorem toRatVec_injective : Function.Injective (toRatVec : (Fin d → ℤ) → Fin d → ℚ) := by
  intro u v h
  funext i
  have := congrFun h i
  simpa [toRatVec] using this

@[simp] theorem toRatVec_add (u v : Fin d → ℤ) : toRatVec (u + v) = toRatVec u + toRatVec v := by
  funext i; simp [toRatVec]
@[simp] theorem toRatVec_zero : toRatVec (0 : Fin d → ℤ) = 0 := by
  funext i; simp [toRatVec]
@[simp] theorem toRatVec_neg (u : Fin d → ℤ) : toRatVec (-u) = -toRatVec u := by
  funext i; simp [toRatVec]
@[simp] theorem toRatVec_sub (u v : Fin d → ℤ) : toRatVec (u - v) = toRatVec u - toRatVec v := by
  funext i; simp [toRatVec]
@[simp] theorem toRatVec_zsmul (n : ℤ) (u : Fin d → ℤ) : toRatVec (n • u) = (n : ℚ) • toRatVec u := by
  funext i; simp [toRatVec]

theorem toRatVec_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℤ) : toRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, toRatVec (f i) := by
  funext i; simp [toRatVec, Finset.sum_apply]

theorem mem_cone_iff {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  exact Iff.rfl

theorem toRatVec_mem_cone {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ s) : toRatVec v ∈ rationalCone s := by
  rw [mem_cone_iff]
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd hv h

theorem zero_mem_cone (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s := by
  rw [mem_cone_iff]
  exact ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

theorem add_mem_cone {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  rw [mem_cone_iff] at hx hy ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_cone {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {t : ℚ} (ht : 0 ≤ t) (hx : x ∈ rationalCone s) :
    t • x ∈ rationalCone s := by
  rw [mem_cone_iff] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp only [mul_smul]

theorem sum_mem_cone {s : Finset (Fin d → ℤ)} {ι : Type*} (t : Finset ι) (f : ι → Fin d → ℚ)
    (hf : ∀ i ∈ t, f i ∈ rationalCone s) : ∑ i ∈ t, f i ∈ rationalCone s := by
  revert hf
  refine Finset.induction_on t ?_ ?_
  · intro _; simpa using zero_mem_cone s
  · intro a t ha ih hf
    rw [Finset.sum_insert ha]
    exact add_mem_cone (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem cone_mono {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  rw [mem_cone_iff] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => if v ∈ s then c v else 0, fun v => by dsimp only; split_ifs <;> first | exact hc v | exact le_refl _, ?_⟩
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v _ hv; simp [hv]

theorem cone_empty : rationalCone (∅ : Finset (Fin d → ℤ)) = {0} := by
  ext x
  rw [mem_cone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, _, rfl⟩; simp
  · rintro rfl; exact ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

theorem coeffs_eq_of_linearIndependent {s : Finset (Fin d → ℤ)}
    (hs : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    {c c' : (Fin d → ℤ) → ℚ} (h : ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ s, c' v • toRatVec v) : ∀ v ∈ s, c v = c' v := by
  intro v hv
  have hsum : ∑ i : (s : Set (Fin d → ℤ)), (c i - c' i) • toRatVec (i : Fin d → ℤ) =
      ∑ w ∈ s, (c w - c' w) • toRatVec w :=
    Finset.sum_finset_coe (fun w => (c w - c' w) • toRatVec w) s
  have key := (Fintype.linearIndependent_iff.mp hs) (fun w => c w - c' w) (by
    show ∑ i : (s : Set (Fin d → ℤ)), (c i - c' i) • toRatVec (i : Fin d → ℤ) = 0
    rw [hsum]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  have := key ⟨v, Finset.mem_coe.mpr hv⟩
  exact sub_eq_zero.mp this

theorem exists_rat_basis_of_int_basis (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) :
    ∃ B : Module.Basis (Fin d) ℚ (Fin d → ℚ), (∀ i, B i = toRatVec (b i)) ∧
      ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ) := by
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range fun i => toRatVec (b i)) := by
    rw [← (Pi.basisFun ℚ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : (Pi.basisFun ℚ (Fin d)) j = toRatVec (Pi.single j 1 : Fin d → ℤ) := by
      funext k; simp [Pi.single_apply]
    rw [hj, ← b.sum_repr (Pi.single j 1 : Fin d → ℤ), toRatVec_sum]
    try simp only [SetLike.mem_coe]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [toRatVec_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank (fun i => toRatVec (b i)) hspan (by simp)
  have hB : ∀ i, B i = toRatVec (b i) := by
    intro i; simp [B]
  refine ⟨B, hB, fun z i => ?_⟩
  have hz : toRatVec z = B.equivFun.symm (fun j => (b.repr z j : ℚ)) := by
    rw [B.equivFun_symm_apply]
    conv_lhs => rw [← b.sum_repr z]
    rw [toRatVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toRatVec_zsmul, hB j]
  have h2 : B.equivFun (toRatVec z) i = (b.repr z i : ℚ) := by
    rw [hz, LinearEquiv.apply_symm_apply]
  rw [← h2, B.equivFun_apply]

theorem basis_repr_toRatVec_basis (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) (B : Module.Basis (Fin d) ℚ (Fin d → ℚ))
    (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ)) (j i : Fin d) :
    B.repr (toRatVec (b j)) i = if j = i then 1 else 0 := by
  rw [hB', b.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem linearIndependent_of_subset_basis {σ : Finset (Fin d → ℤ)} (b : Module.Basis (Fin d) ℤ (Fin d → ℤ))
    (B : Module.Basis (Fin d) ℚ (Fin d → ℚ)) (hB : ∀ i, B i = toRatVec (b i))
    (hσ : (σ : Set (Fin d → ℤ)) ⊆ Set.range b) :
    LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) := by
  have hchoose : ∀ v : (σ : Set (Fin d → ℤ)), ∃ i, b i = v := fun v => hσ v.2
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    rw [← hf v, ← hf w, h]
  have e : (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) = B ∘ f := by
    funext v; simp [hB, hf]
  rw [e]
  exact B.linearIndependent.comp f hinj

theorem mem_cone_iff_basis_repr {σ : Finset (Fin d → ℤ)} (b : Module.Basis (Fin d) ℤ (Fin d → ℤ))
    (B : Module.Basis (Fin d) ℚ (Fin d → ℚ)) (hB : ∀ i, B i = toRatVec (b i))
    (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ))
    (hσ : (σ : Set (Fin d → ℤ)) ⊆ Set.range b) (x : Fin d → ℚ) :
    x ∈ rationalCone σ ↔ (∀ i, 0 ≤ B.repr x i) ∧ ∀ i, b i ∉ σ → B.repr x i = 0 := by
  constructor
  · rw [mem_cone_iff]
    rintro ⟨c, hc, rfl⟩
    have key : ∀ i, B.repr (∑ v ∈ σ, c v • toRatVec v) i = if b i ∈ σ then c (b i) else 0 := by
      intro i
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hB']
      have hterm : ∀ v ∈ σ, c v * (b.repr v i : ℚ) = if v = b i then c v else 0 := by
        intro v hv
        obtain ⟨j, rfl⟩ := hσ (Finset.mem_coe.mpr hv)
        rw [b.repr_self, Finsupp.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : b j ≠ b i := fun h => hji (b.injective h)
          simp [hji, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [key i]; split_ifs
      · exact hc _
      · exact le_refl _
    · rw [key i]; simp [hi]
  · rintro ⟨h0, h1⟩
    rw [mem_cone_iff]
    refine ⟨fun v => ∑ i, if b i = v then B.repr x i else 0,
      fun v => Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact h0 i | exact le_refl _, ?_⟩
    calc x = ∑ i, B.repr x i • B i := (B.sum_repr x).symm
      _ = ∑ i, ∑ v ∈ σ, (if b i = v then B.repr x i else 0) • toRatVec v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : b i ∈ σ
          · rw [Finset.sum_eq_single (b i)]
            · simp [hB]
            · intro v _ hv; simp [Ne.symm hv]
            · intro h; exact absurd hi h
          · rw [h1 i hi, zero_smul]
            refine (Finset.sum_eq_zero fun v hv => ?_).symm
            have : b i ≠ v := fun h => hi (h ▸ hv)
            simp [this]
      _ = ∑ v ∈ σ, (∑ i, if b i = v then B.repr x i else 0) • toRatVec v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_smul]

theorem exists_basis_of_mem_cones {Δ : RegularFan d} {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) :
    ∃ (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) (B : Module.Basis (Fin d) ℚ (Fin d → ℚ)),
      (σ : Set (Fin d → ℤ)) ⊆ Set.range b ∧ (∀ i, B i = toRatVec (b i)) ∧
        ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ) := by
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  obtain ⟨B, hB, hB'⟩ := exists_rat_basis_of_int_basis b
  exact ⟨b, B, hb, hB, hB'⟩

theorem linearIndependent_of_mem_cones {Δ : RegularFan d} {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) :
    LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) := by
  obtain ⟨b, B, hσ', hB, -⟩ := exists_basis_of_mem_cones hσ
  exact linearIndependent_of_subset_basis b B hB hσ'

theorem isPrimitive_basis (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) (i : Fin d) : IsPrimitive (b i) := by
  show Finset.univ.gcd (b i) = 1
  have hdvd : ∀ j, ∃ c, b i j = Finset.univ.gcd (b i) * c := fun j => Finset.gcd_dvd (Finset.mem_univ j)
  choose w hw using hdvd
  have hbi : b i = Finset.univ.gcd (b i) • w := by
    funext j; rw [Pi.smul_apply, smul_eq_mul, ← hw j]
  have h1 : b.repr (b i) i = b.repr (Finset.univ.gcd (b i) • w) i := by rw [← hbi]
  rw [b.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have hnorm : normalize (Finset.univ.gcd (b i)) = Finset.univ.gcd (b i) := Finset.normalize_gcd
  exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self hnorm) ⟨_, h1⟩

theorem isPrimitive_of_mem_cones {Δ : RegularFan d} {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) {v : Fin d → ℤ} (hv : v ∈ σ) :
    IsPrimitive v := by
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  obtain ⟨i, rfl⟩ := hb (Finset.mem_coe.mpr hv)
  exact isPrimitive_basis b i

theorem exists_coordinateSum_functional {Δ : RegularFan d} {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) :
    ∃ L : (Fin d → ℚ) →ₗ[ℚ] ℚ, (∀ v ∈ σ, L (toRatVec v) = 1) ∧ ∀ x ∈ rationalCone σ, 0 ≤ L x := by
  obtain ⟨b, B, hσb, hB, hB'⟩ := exists_basis_of_mem_cones hσ
  have hL : ∀ x, (∑ i, B.coord i) x = ∑ i, B.repr x i := by
    intro x
    simp only [LinearMap.sum_apply, Module.Basis.coord_apply]
  refine ⟨∑ i, B.coord i, fun v hv => ?_, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := hσb (Finset.mem_coe.mpr hv)
    rw [hL]
    simp [basis_repr_toRatVec_basis b B hB' j]
  · rw [hL]
    exact Finset.sum_nonneg fun i _ => ((mem_cone_iff_basis_repr b B hB hB' hσb x).mp hx).1 i

variable {m : ℕ}

@[simp] theorem projInt_liftWithHeight (v : Fin m → ℤ) (h : ℤ) : projInt (liftWithHeight v h) = v := by
  funext i; simp [projInt, liftWithHeight]
@[simp] theorem liftWithHeight_last (v : Fin m → ℤ) (h : ℤ) : liftWithHeight v h (Fin.last m) = h := by
  simp [liftWithHeight]
theorem projRat_toRatVec (z : Fin (m + 1) → ℤ) : projRat (toRatVec z) = toRatVec (projInt z) := rfl
theorem heightCoord_toRatVec (z : Fin (m + 1) → ℤ) : heightCoord (toRatVec z) = (z (Fin.last m) : ℚ) := rfl
@[simp] theorem projRat_toRatVec_liftWithHeight (v : Fin m → ℤ) (h : ℤ) : projRat (toRatVec (liftWithHeight v h)) = toRatVec v := by
  rw [projRat_toRatVec, projInt_liftWithHeight]
@[simp] theorem heightCoord_toRatVec_liftWithHeight (v : Fin m → ℤ) (h : ℤ) : heightCoord (toRatVec (liftWithHeight v h)) = h := by
  rw [heightCoord_toRatVec, liftWithHeight_last]

def projRatLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun := projRat
  map_add' x y := by funext i; simp [projRat]
  map_smul' c x := by funext i; simp [projRat]

def heightCoordLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (Fin.last m)

@[simp] theorem projRatLinearMap_apply (x : Fin (m + 1) → ℚ) : projRatLinearMap x = projRat x := rfl
@[simp] theorem heightCoordLinearMap_apply (x : Fin (m + 1) → ℚ) : heightCoordLinearMap x = heightCoord x := rfl

theorem projRat_add (x y : Fin (m + 1) → ℚ) : projRat (x + y) = projRat x + projRat y := by
  rfl
theorem projRat_smul (c : ℚ) (x : Fin (m + 1) → ℚ) : projRat (c • x) = c • projRat x := by
  rfl
theorem projRat_sum {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) : projRat (∑ i ∈ s, f i) = ∑ i ∈ s, projRat (f i) := by
  funext i; simp [projRat, Finset.sum_apply]
theorem heightCoord_add (x y : Fin (m + 1) → ℚ) : heightCoord (x + y) = heightCoord x + heightCoord y := by
  rfl
theorem heightCoord_smul (c : ℚ) (x : Fin (m + 1) → ℚ) : heightCoord (c • x) = c * heightCoord x := by
  rfl
theorem heightCoord_sum {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) : heightCoord (∑ i ∈ s, f i) = ∑ i ∈ s, heightCoord (f i) := by
  simp [heightCoord, Finset.sum_apply]
@[simp] theorem projRat_vertical : projRat (vertical : Fin (m + 1) → ℚ) = 0 := by
  funext i; simp [projRat, vertical, (Fin.castSucc_lt_last i).ne]
@[simp] theorem heightCoord_vertical : heightCoord (vertical : Fin (m + 1) → ℚ) = 1 := by
  simp [heightCoord, vertical]

theorem snoc_projRat_heightCoord (x : Fin (m + 1) → ℚ) : Fin.snoc (α := fun _ => ℚ) (projRat x) (heightCoord x) = x := by
  exact Fin.snoc_init_self x

theorem ext_projRat_heightCoord {x y : Fin (m + 1) → ℚ} (h1 : projRat x = projRat y) (h2 : heightCoord x = heightCoord y) : x = y := by
  rw [← snoc_projRat_heightCoord x, ← snoc_projRat_heightCoord y, h1, h2]

@[simp] theorem projInt_lowerVertex (v : Fin m → ℤ) : projInt (lowerVertex v) = v := by
  exact projInt_liftWithHeight v 0
@[simp] theorem lowerVertex_last (v : Fin m → ℤ) : lowerVertex v (Fin.last m) = 0 := by
  exact liftWithHeight_last v 0
@[simp] theorem projInt_upperVertex (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (w : Fin m → ℤ) : projInt (upperVertex Δ₀ Δ' ψ w) = w := by
  exact projInt_liftWithHeight w _
@[simp] theorem upperVertex_last (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (w : Fin m → ℤ) :
    upperVertex Δ₀ Δ' ψ w (Fin.last m) = upperVertexHeight Δ₀ Δ' ψ w := by
  exact liftWithHeight_last w _

theorem lowerVertex_injective : Function.Injective (lowerVertex : (Fin m → ℤ) → Fin (m + 1) → ℤ) := by
  intro v w h
  have := congrArg projInt h
  simpa using this
theorem upperVertex_injective (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Function.Injective (upperVertex Δ₀ Δ' ψ) := by
  intro v w h
  have := congrArg projInt h
  simpa using this

theorem image_projRat_cone_subset_iff {σ : Finset (Fin (m + 1) → ℤ)} {s : Finset (Fin m → ℤ)} :
    projRat '' rationalCone σ ⊆ rationalCone s ↔ ∀ p ∈ σ, toRatVec (projInt p) ∈ rationalCone s := by
  constructor
  · intro h p hp
    exact h ⟨toRatVec p, toRatVec_mem_cone hp, projRat_toRatVec p⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_cone_iff] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [projRat_sum]
    exact sum_mem_cone σ _ fun p hp => by
      rw [projRat_smul, projRat_toRatVec]
      exact smul_mem_cone (hc p) (h p hp)

end Desingularization.WeakFactorization.Fans.Cobordism
