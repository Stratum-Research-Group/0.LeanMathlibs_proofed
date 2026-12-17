import Desingularization.WeakFactorization.Fans.Cobordism.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {d m : ℕ}

theorem mem_cone_iff' {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  exact Iff.rfl

theorem toRatVec_mem_cone' {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ s) : toRatVec v ∈ rationalCone s := by
  refine ⟨fun u => if u = v then 1 else 0, fun u => ?_, ?_⟩
  · show (0 : ℚ) ≤ if u = v then 1 else 0
    split_ifs <;> norm_num
  · show toRatVec v = ∑ u ∈ s, (if u = v then (1 : ℚ) else 0) • toRatVec u
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' s v, if_pos hv]

theorem zero_mem_cone' (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s := by
  exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem add_mem_cone' {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

theorem smul_mem_cone' {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {t : ℚ} (ht : 0 ≤ t) (hx : x ∈ rationalCone s) :
    t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

theorem sum_mem_cone' {s : Finset (Fin d → ℤ)} {ι : Type*} (t : Finset ι) (f : ι → Fin d → ℚ)
    (hf : ∀ i ∈ t, f i ∈ rationalCone s) : ∑ i ∈ t, f i ∈ rationalCone s := by
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_cone' s
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_cone' (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem cone_mono' {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact sum_mem_cone' s (fun v => c v • toRatVec v)
    (fun v hv => smul_mem_cone' (hc v) (toRatVec_mem_cone' (h hv)))

theorem coeffs_eq_of_linearIndependent' {s : Finset (Fin d → ℤ)}
    (hs : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    {c c' : (Fin d → ℤ) → ℚ} (h : ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ s, c' v • toRatVec v) : ∀ v ∈ s, c v = c' v := by
  intro v hv
  have hsub : ∑ u ∈ s, (c u - c' u) • toRatVec u = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have key := linearIndependent_iff'.mp hs s.attach (fun u => c u - c' u)
    ((Finset.sum_attach s (fun u => (c u - c' u) • toRatVec u)).trans hsub)
    ⟨v, hv⟩ (Finset.mem_attach s ⟨v, hv⟩)
  exact sub_eq_zero.mp key

theorem cone_empty' : rationalCone (∅ : Finset (Fin d → ℤ)) = {0} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, -, rfl⟩
    simp
  · rintro rfl
    exact zero_mem_cone' _

theorem linearIndependent_toRatVec_basis (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) :
    LinearIndependent ℚ (fun i => toRatVec (b i)) := by
  let f : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) :=
    { toFun := toRatVec
      map_add' := fun v w => by funext i; simp [toRatVec]
      map_smul' := fun a v => by funext i; simp [toRatVec] }
  have hf : Function.Injective f := by
    intro v w hvw
    funext i
    have := congrFun hvw i
    simpa [f, toRatVec] using this
  have hZ : LinearIndependent ℤ (fun i => toRatVec (b i)) :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot_of_injective hf)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZ

theorem linearIndependent_of_mem_cones' (Δ : RegularFan d) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) :
    LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) := by
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  have hmem : ∀ v : (σ : Set (Fin d → ℤ)), ∃ i, b i = v := fun v => hb v.2
  let g : ↥(σ : Set (Fin d → ℤ)) → Fin d := fun v => Classical.choose (hmem v)
  have hg : ∀ v : ↥(σ : Set (Fin d → ℤ)), b (g v) = v := fun v => Classical.choose_spec (hmem v)
  have hinj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    rw [← hg v, ← hg w, hvw]
  have h := (linearIndependent_toRatVec_basis b).comp g hinj
  have hfun : (fun v : ↥(σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) =
      (fun i => toRatVec (b i)) ∘ g := by
    funext v
    simp only [Function.comp, hg v]
  rw [hfun]
  exact h

theorem cone_subset_cone_of_forall {s t : Finset (Fin d → ℤ)} (h : ∀ v ∈ s, toRatVec v ∈ rationalCone t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact sum_mem_cone' s (fun v => c v • toRatVec v)
    (fun v hv => smul_mem_cone' (hc v) (h v hv))

theorem sum_smul_toRatVec_eq_sum_ite {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) (c : (Fin d → ℤ) → ℚ) :
    ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ t, (if v ∈ s then c v else 0) • toRatVec v := by
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
  · intro v _ hv
    rw [if_neg hv, zero_smul]

theorem mem_of_toRatVec_mem_cone (Δ : RegularFan d) {σ σ' : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) (hσ' : σ' ∈ Δ.cones)
    {v : Fin d → ℤ} (hv : v ∈ σ') (hx : toRatVec v ∈ rationalCone σ) : v ∈ σ := by
  have hv' : toRatVec v ∈ rationalCone σ' := toRatVec_mem_cone' hv
  have hboth : toRatVec v ∈ rationalCone (σ ∩ σ') := by
    rw [← Δ.cone_inter σ hσ σ' hσ']
    exact ⟨hx, hv'⟩
  obtain ⟨c, -, hc⟩ := mem_cone_iff'.mp hboth
  rw [sum_smul_toRatVec_eq_sum_ite (Finset.inter_subset_right) c] at hc
  have hone : toRatVec v = ∑ u ∈ σ', (if u = v then (1 : ℚ) else 0) • toRatVec u := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' σ' v, if_pos hv]
  have hcoef := coeffs_eq_of_linearIndependent' (linearIndependent_of_mem_cones' Δ hσ')
    (hc.symm.trans hone) v hv
  by_contra hvσ
  have hni : v ∉ σ ∩ σ' := fun hvi => hvσ (Finset.mem_inter.mp hvi).1
  rw [if_neg hni, if_pos rfl] at hcoef
  exact zero_ne_one hcoef

theorem projRat_sum' {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, f i) = ∑ i ∈ s, projRat (f i) := by
  funext i
  simp [projRat, Finset.sum_apply]

theorem projRat_smul' (t : ℚ) (x : Fin (m + 1) → ℚ) : projRat (t • x) = t • projRat x := rfl

@[simp] theorem projRat_toRatVec_liftWithHeight' (v : Fin m → ℤ) (h : ℤ) : projRat (toRatVec (liftWithHeight v h)) = toRatVec v := by
  funext i
  simp [projRat, toRatVec, liftWithHeight, Fin.snoc_castSucc]

@[simp] theorem projRat_toRatVec_lowerVertex (v : Fin m → ℤ) : projRat (toRatVec (lowerVertex v)) = toRatVec v := by
  exact projRat_toRatVec_liftWithHeight' v 0

@[simp] theorem projRat_toRatVec_upperVertex (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (w : Fin m → ℤ) :
    projRat (toRatVec (upperVertex Δ₀ Δ' ψ w)) = toRatVec w := by
  exact projRat_toRatVec_liftWithHeight' w _

@[simp] theorem liftWithHeight_last' (v : Fin m → ℤ) (h : ℤ) : liftWithHeight v h (Fin.last m) = h := by
  simp [liftWithHeight, Fin.snoc_last]

@[simp] theorem projInt_liftWithHeight' (v : Fin m → ℤ) (h : ℤ) : projInt (liftWithHeight v h) = v := by
  funext i
  simp [projInt, liftWithHeight, Fin.snoc_castSucc]

theorem liftWithHeight_inj {v w : Fin m → ℤ} {a b : ℤ} (h : liftWithHeight v a = liftWithHeight w b) : v = w ∧ a = b := by
  refine ⟨?_, ?_⟩
  · have := congrArg projInt h
    simpa using this
  · have := congrFun h (Fin.last m)
    simpa using this

theorem lowerVertex_injective' : Function.Injective (lowerVertex : (Fin m → ℤ) → Fin (m + 1) → ℤ) := by
  intro v w h
  exact (liftWithHeight_inj h).1

theorem upperVertex_injective' (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Function.Injective (upperVertex Δ₀ Δ' ψ) := by
  intro v w h
  exact (liftWithHeight_inj h).1

theorem image_projRat_cone_subset_of_forall {τ : Finset (Fin (m + 1) → ℤ)} {C : Finset (Fin m → ℤ)}
    (h : ∀ v ∈ τ, projRat (toRatVec v) ∈ rationalCone C) : projRat '' rationalCone τ ⊆ rationalCone C := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, rfl⟩ := hx
  rw [projRat_sum']
  exact sum_mem_cone' τ (fun v => projRat (c v • toRatVec v))
    (fun v hv => by
      show projRat (c v • toRatVec v) ∈ rationalCone C
      rw [projRat_smul']
      exact smul_mem_cone' (hc v) (h v hv))

theorem subset_rays_of_mem_cones' {Δ : RegularFan m} {σ : Finset (Fin m → ℤ)} (h : σ ∈ Δ.cones) : σ ⊆ rays Δ := by
  intro v hv
  unfold rays
  exact Finset.mem_biUnion.mpr ⟨σ, h, hv⟩

theorem mem_cobordismCones_iff' {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} {σ : Finset (Fin (m + 1) → ℤ)} :
    σ ∈ cobordismCones Δ₀ Δ' ψ ↔ ∃ σ₀ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q ∧ σ = P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) := by
  unfold cobordismCones
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨σ₀, P, Q⟩, ⟨-, hadm⟩, rfl⟩
    exact ⟨σ₀, P, Q, hadm, rfl⟩
  · rintro ⟨σ₀, P, Q, hadm, rfl⟩
    refine ⟨⟨σ₀, P, Q⟩, ⟨⟨hadm.1, ?_, hadm.2.2.1⟩, hadm⟩, rfl⟩
    exact hadm.2.1.trans (subset_rays_of_mem_cones' hadm.1)

theorem admissibleFacePair_mono' {Δ₀ Δ' : RegularFan m} {σ₀ P Q P' Q' : Finset (Fin m → ℤ)} (h : AdmissibleFacePair Δ₀ Δ' σ₀ P Q)
    (hP : P' ⊆ P) (hQ : Q' ⊆ Q) : AdmissibleFacePair Δ₀ Δ' σ₀ P' Q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, hP.trans h2, Δ'.face_mem Q h3 Q' hQ, (cone_mono' hQ).trans h4,
    fun p hp => (cone_mono' hQ).trans (h5 p (hP hp))⟩

theorem lexAbove_subset (σ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) : lexAbove σ p ⊆ σ := by
  unfold lexAbove
  exact Finset.filter_subset _ _

theorem lexAbove_mem_cones' {Δ : RegularFan m} {σ : Finset (Fin m → ℤ)} (h : σ ∈ Δ.cones) (p : Fin m → ℤ) :
    lexAbove σ p ∈ Δ.cones := by
  exact Δ.face_mem σ h _ (lexAbove_subset σ p)

end Desingularization.WeakFactorization.Fans.Cobordism
