import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SupportedInIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra AddMonoidAlgebra
universe u

namespace PolytopeSubalgebraNormality

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  simp [laurentMonomial]

noncomputable def monomial (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) : K :=
  laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n

noncomputable def monomialHom (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Multiplicative (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →* K where
  toFun t := monomial e Q y W (Multiplicative.toAdd t)
  map_one' := by simp [monomial, laurentMonomial_zero]
  map_mul' a b := by
    simp only [monomial, toAdd_mul, Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add, laurentMonomial_add]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    ring

noncomputable def monomialEval (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →ₐ[k] K :=
  lift k K _ (monomialHom e Q y W)

theorem monomialEval_apply (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (x) :
    monomialEval (k := k) e Q y W x = x.coeff.sum fun a b => b • monomial e Q y W a := by
  rw [monomialEval, lift_apply]; rfl

theorem monomialEval_injective (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (h : LogMonomialsLinearIndependent (k := k) e Q y W) : Function.Injective (monomialEval (k := k) e ⊤ y W) := by
  have h' : LinearIndependent k (monomial e ⊤ y W) :=
    h.comp (fun t : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ) => ((t.1 : Fin r → ℤ), t.2))
      (fun a b hab => Prod.ext (Subtype.ext (congrArg Prod.fst hab :)) (congrArg Prod.snd hab :))
  intro x x' hxx
  rw [monomialEval_apply, monomialEval_apply] at hxx
  have h2 : Finsupp.linearCombination k (monomial e ⊤ y W) x.coeff =
      Finsupp.linearCombination k (monomial e ⊤ y W) x'.coeff := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]; exact hxx
  exact coeff_injective (h' h2)

theorem smul_monomial_mem_monoidTermAlgebra (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (t : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) (b : k) (hb : (b, (t.1 : Fin r → ℤ)) ∈ Q) :
    b • monomial e ⊤ y W t ∈ monoidTermAlgebra (vk := vk) e Q y W := by
  rw [Algebra.smul_def, monomial, ← mul_assoc]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hb, rfl⟩))) ?_
  refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
  rcases i with i | i
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d : ℕ}

abbrev CoordIndex (r c d : ℕ) := Fin r ⊕ (Fin c ⊕ Fin d)

noncomputable def embedExponents (Q : AddSubmonoid (Fin r → ℤ)) : Q × ((Fin c ⊕ Fin d) →₀ ℕ) →+ (CoordIndex r c d → ℤ) where
  toFun t := Sum.elim (t.1 : Fin r → ℤ) (fun i => (t.2 i : ℤ))
  map_zero' := by funext i; rcases i with i | i <;> simp
  map_add' a b := by funext i; rcases i with i | i <;> simp

noncomputable def productImage (c d : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (CoordIndex r c d → ℤ) :=
  AddMonoidHom.mrange (embedExponents (c := c) (d := d) Q)

theorem mem_productImage_iff (Q : AddSubmonoid (Fin r → ℤ)) (a : CoordIndex r c d → ℤ) :
    a ∈ productImage c d Q ↔ (fun i => a (Sum.inl i)) ∈ Q ∧ ∀ i, 0 ≤ a (Sum.inr i) := by
  rw [productImage, AddMonoidHom.mem_mrange]
  constructor
  · rintro ⟨⟨q, v⟩, rfl⟩
    exact ⟨q.2, fun i => by simp [embedExponents]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨_, h1⟩, Finsupp.equivFunOnFinite.symm fun i => (a (Sum.inr i)).toNat), ?_⟩
    funext i
    rcases i with i | i
    · rfl
    · simpa [embedExponents] using h2 i

theorem embedExponents_injective (Q : AddSubmonoid (Fin r → ℤ)) : Function.Injective (embedExponents (c := c) (d := d) Q) := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ h
  have h1 : (q : Fin r → ℤ) = q' := funext fun i => by simpa [embedExponents] using congrFun h (Sum.inl i)
  have h2 : v = v' := Finsupp.ext fun i => by simpa [embedExponents] using congrFun h (Sum.inr i)
  rw [Subtype.ext h1, h2]

theorem productImage_fg (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) : (productImage c d Q).FG := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  have : AddMonoid.FG ((Fin c ⊕ Fin d) →₀ ℕ) := Module.Finite.iff_addMonoid_fg.1 inferInstance
  rw [productImage, AddMonoidHom.mrange_eq_map]
  exact AddMonoid.FG.fg_top.map _

theorem mem_productImage_of_nsmul_mem (Q : AddSubmonoid (Fin r → ℤ)) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ productImage c d Q → a ∈ productImage c d Q := by
  intro a n hn h
  rw [mem_productImage_iff] at h ⊢
  refine ⟨hsat _ n hn h.1, fun i => ?_⟩
  have := h.2 i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn)).1 this

theorem exists_add_mem_productImage (Q : AddSubmonoid (Fin r → ℤ)) (hcl : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    ∀ g, ∃ c' ∈ productImage c d Q, c' + g ∈ productImage c d Q := by
  intro g
  obtain ⟨c1, hc1, hc1g⟩ := exists_add_mem_of_closure_eq_top Q hcl (fun i => g (Sum.inl i))
  refine ⟨Sum.elim c1 (fun i => |g (Sum.inr i)|), ?_, ?_⟩ <;> rw [mem_productImage_iff]
  · exact ⟨hc1, fun i => by simp⟩
  · refine ⟨hc1g, fun i => ?_⟩
    simp only [Pi.add_apply, Sum.elim_inr]
    linarith [neg_abs_le (g (Sum.inr i))]

noncomputable def embedAlgHom (Q : AddSubmonoid (Fin r → ℤ)) :
    AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →ₐ[k] AddMonoidAlgebra k (CoordIndex r c d → ℤ) :=
  mapDomainAlgHom k k (embedExponents Q)

theorem range_embedAlgHom (Q : AddSubmonoid (Fin r → ℤ)) :
    ((embedAlgHom (k := k) (c := c) (d := d) Q).restrictScalars vk.integer).range = supportedIn (vk := vk) (productImage c d Q) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    intro a ha
    change a ∈ (mapDomain (embedExponents Q) x).coeff.support at ha
    rw [coeff_mapDomain] at ha
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    exact AddMonoidHom.mem_mrange.2 ⟨p, rfl⟩
  · intro x hx
    rw [← sum_coeff_single x]
    refine Subalgebra.sum_mem _ fun a ha => ?_
    obtain ⟨p, rfl⟩ := AddMonoidHom.mem_mrange.1 (hx a ha)
    exact ⟨single p (x.coeff (embedExponents Q p)), by simp [embedAlgHom, mapDomain_single]⟩

end

section
variable {k : Type*} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {G : Type*} [AddCommGroup G]

theorem twistedNorm_mul_le (τ : Multiplicative G →* k) (x y : AddMonoidAlgebra k G) (A B : NNReal)
    (hx : ∀ a, vk (x.coeff a * τ (Multiplicative.ofAdd a)) ≤ A)
    (hy : ∀ a, vk (y.coeff a * τ (Multiplicative.ofAdd a)) ≤ B) (a : G) :
    vk ((x * y).coeff a * τ (Multiplicative.ofAdd a)) ≤ A * B := by
  classical
  simp_rw [coeff_mul, Finsupp.sum]
  rw [Finset.sum_mul]
  refine vk.map_sum_le fun a1 _ => ?_
  rw [Finset.sum_mul]
  refine vk.map_sum_le fun a2 _ => ?_
  split_ifs with h
  · subst h
    rw [ofAdd_add, τ.map_mul, mul_mul_mul_comm, vk.map_mul]
    exact mul_le_mul' (hx a1) (hy a2)
  · simp

def twistedNormUnitBall (τ : Multiplicative G →* k) : Subalgebra vk.integer (AddMonoidAlgebra k G) where
  carrier := {x | ∀ a, vk (x.coeff a * τ (Multiplicative.ofAdd a)) ≤ 1}
  mul_mem' := by
    intro x y hx hy a
    have := twistedNorm_mul_le τ x y 1 1 hx hy a
    rwa [one_mul] at this
  add_mem' := by
    intro x y hx hy a
    change vk ((x.coeff a + y.coeff a) * _) ≤ 1
    rw [add_mul]
    exact vk.map_add_le (hx a) (hy a)
  algebraMap_mem' r := by
    classical
    intro a
    have : (algebraMap vk.integer (AddMonoidAlgebra k G) r).coeff = Finsupp.single 0 (r : k) := by
      simp only [Algebra.algebraMap_eq_smul_one, one_def, AddMonoidAlgebra.smul_single, coeff]
      congr 1; rw [Algebra.smul_def, mul_one]; rfl
    rw [this, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [ofAdd_zero, map_one, mul_one]
      exact r.2
    · simp

theorem single_mem_twistedNormUnitBall (τ : Multiplicative G →* k) (g : G) (b : k)
    (h : vk (b * τ (Multiplicative.ofAdd g)) ≤ 1) : single g b ∈ twistedNormUnitBall (vk := vk) τ := by
  classical
  intro a
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h'
  · subst h'; exact h
  · simp

theorem twistedNorm_le_of_mem_span (τ : Multiplicative G →* k) (T : Set (AddMonoidAlgebra k G)) (C : NNReal)
    (hT : ∀ z ∈ T, ∀ a, vk (z.coeff a * τ (Multiplicative.ofAdd a)) ≤ C) (y : AddMonoidAlgebra k G)
    (hy : y ∈ Submodule.span (twistedNormUnitBall (vk := vk) τ) T) :
    ∀ a, vk (y.coeff a * τ (Multiplicative.ofAdd a)) ≤ C := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact hT z hz
  | zero => intro a; simp
  | add z w _ _ hz hw =>
    intro a
    change vk ((z.coeff a + w.coeff a) * _) ≤ C
    rw [add_mul]
    exact vk.map_add_le (hz a) (hw a)
  | smul s z _ hz =>
    intro a
    rw [Subalgebra.smul_def, smul_eq_mul]
    have := twistedNorm_mul_le τ (s : AddMonoidAlgebra k G) z 1 C s.2 hz a
    rwa [one_mul] at this

variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem valuation_leadingTerm_le_one_of_isIntegral (τ : Multiplicative G →* k) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (x : AddMonoidAlgebra k G) (hx : IsIntegral (twistedNormUnitBall (vk := vk) τ) x) (g : G)
    (hmax : ∀ a ∈ x.coeff.support, D a ≤ D g) : vk (x.coeff g * τ (Multiplicative.ofAdd g)) ≤ 1 := by
  classical
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  obtain ⟨C, hTC⟩ : ∃ C : NNReal, ∀ z ∈ (T : Set (AddMonoidAlgebra k G)), ∀ a,
      vk (z.coeff a * τ (Multiplicative.ofAdd a)) ≤ C := by
    refine ⟨T.sup fun z => z.coeff.support.sup fun a => vk (z.coeff a * τ (Multiplicative.ofAdd a)),
      fun z hz a => ?_⟩
    by_cases ha : a ∈ z.coeff.support
    · exact le_trans (Finset.le_sup (f := fun a => vk (z.coeff a * τ (Multiplicative.ofAdd a))) ha)
        (Finset.le_sup (f := fun z : AddMonoidAlgebra k G =>
          z.coeff.support.sup fun a => vk (z.coeff a * τ (Multiplicative.ofAdd a))) (Finset.mem_coe.1 hz))
    · rw [Finsupp.notMem_support_iff.1 ha]; simp
  by_contra hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
  have hxj : x ^ j ∈ Submodule.span (twistedNormUnitBall (vk := vk) τ) (T : Set _) := by
    rw [hT, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j
  have h1 := twistedNorm_le_of_mem_span τ _ C hTC _ hxj (j • g)
  rw [(coeff_pow_nsmul_of_max_support D hD hadd x g hmax j).1, ofAdd_nsmul, map_pow, ← mul_pow, map_pow] at h1
  exact absurd h1 (not_le.2 hj)

theorem mem_twistedNormUnitBall_of_isIntegral (τ : Multiplicative G →* k) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b) :
    ∀ x : AddMonoidAlgebra k G, IsIntegral (twistedNormUnitBall (vk := vk) τ) x → x ∈ twistedNormUnitBall (vk := vk) τ := by
  classical
  suffices H : ∀ N, ∀ x : AddMonoidAlgebra k G, x.coeff.support.card = N →
      IsIntegral (twistedNormUnitBall (vk := vk) τ) x → x ∈ twistedNormUnitBall (vk := vk) τ from fun x => H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hx
  by_cases h0 : x.coeff.support = ∅
  · intro a
    rw [Finsupp.notMem_support_iff.1 (by rw [h0]; simp : a ∉ x.coeff.support)]; simp
  obtain ⟨g, hg, hmax⟩ :=
    Finset.exists_max_image x.coeff.support D (Finset.nonempty_iff_ne_empty.2 h0)
  have hs : single g (x.coeff g) ∈ twistedNormUnitBall (vk := vk) τ :=
    single_mem_twistedNormUnitBall τ g _ (valuation_leadingTerm_le_one_of_isIntegral τ D hD hadd x hx g hmax)
  have hsi : IsIntegral (twistedNormUnitBall (vk := vk) τ) (single g (x.coeff g)) :=
    isIntegral_algebraMap (x := (⟨_, hs⟩ : twistedNormUnitBall (vk := vk) τ))
  have hx' : x.erase g = x - single g (x.coeff g) := by
    rw [eq_sub_iff_add_eq, add_comm, single_add_erase]
  have hmem : x.erase g ∈ twistedNormUnitBall (vk := vk) τ := by
    refine ih _ ?_ (x.erase g) rfl (hx' ▸ hx.sub hsi)
    rw [← hN, coeff_erase, Finsupp.support_erase]
    exact Finset.card_erase_lt_of_mem hg
  rw [← single_add_erase g x]
  exact add_mem hs hmem

theorem isIntegral_map_of_le_comap {o A B : Type*} [CommRing o] [CommRing A] [CommRing B] [Algebra o A] [Algebra o B]
    (f : A →ₐ[o] B) (S : Subalgebra o B) (S' : Subalgebra o A) (h : S' ≤ S.comap f) {x : A}
    (hx : IsIntegral S' x) : IsIntegral S (f x) :=
  hx.map_of_comp_eq (((f : A →+* B).comp (algebraMap S' A)).codRestrict S fun z => h z.2) (f : A →+* B)
    (RingHom.ext fun _ => rfl)

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d m : ℕ}

def twistCharacter (c d : ℕ) (t : Fin r → kˣ) : Multiplicative (CoordIndex r c d → ℤ) →* k where
  toFun a := ((∏ i, t i ^ (Multiplicative.toAdd a) (Sum.inl i) : kˣ) : k)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

def polytopeSubalgebra (c d : ℕ) (t : Fin m → Fin r → kˣ) :
    Subalgebra vk.integer (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :=
  ⨅ s, (twistedNormUnitBall (vk := vk) (twistCharacter c d (t s))).comap ((embedAlgHom (k := k) (c := c) (d := d) ⊤).restrictScalars vk.integer)

theorem single_mem_polytopeSubalgebra (t : Fin m → Fin r → kˣ) (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) (b : k)
    (hb : (b, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid vk t) : single p b ∈ polytopeSubalgebra (vk := vk) c d t := by
  refine Algebra.mem_iInf.2 fun s => (Subalgebra.mem_comap _ _ _).2 ?_
  have h1 : ((embedAlgHom (k := k) (c := c) (d := d) ⊤).restrictScalars vk.integer) (single p b) = single (embedExponents ⊤ p) b := by
    simp [embedAlgHom, mapDomain_single]
  rw [h1]
  exact single_mem_twistedNormUnitBall _ _ _ (hb s)

theorem coeff_mem_polytopeMonoid_of_mem_polytopeSubalgebra (t : Fin m → Fin r → kˣ)
    (x : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : x ∈ polytopeSubalgebra (vk := vk) c d t)
    (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) : (x.coeff p, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s
  have h1 := (Subalgebra.mem_comap _ _ _).1 (Algebra.mem_iInf.1 hx s) (embedExponents ⊤ p)
  change vk ((mapDomain (embedExponents ⊤) x).coeff (embedExponents ⊤ p) * _) ≤ 1 at h1
  rw [coeff_mapDomain, Finsupp.mapDomain_apply_of_injective (embedExponents_injective ⊤)] at h1
  exact h1

theorem map_polytopeSubalgebra_monomialEval (e : Fin r → Kˣ) (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K) :
    (polytopeSubalgebra (vk := vk) c d t).map ((monomialEval (k := k) e ⊤ y W).restrictScalars vk.integer) =
      monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change monomialEval (k := k) e ⊤ y W x ∈ _
    rw [monomialEval_apply]
    exact Subalgebra.sum_mem _ fun a _ => smul_monomial_mem_monoidTermAlgebra e _ y W a _ (coeff_mem_polytopeMonoid_of_mem_polytopeSubalgebra t x hx a)
  · refine Algebra.adjoin_le ?_
    rintro f ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨single (⟨q.2, trivial⟩, 0) q.1, single_mem_polytopeSubalgebra t _ _ hq, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, monomialTerm, laurentMonomial, Algebra.smul_def]
    · refine ⟨single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_polytopeSubalgebra t _ _ Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
    · refine ⟨single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_polytopeSubalgebra t _ _ Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]

end

end PolytopeSubalgebraNormality

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality in
theorem monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : MonoidTermAlgebraIsIntegrallyClosed vk := by
  rintro K _ _ r c d e Q y W ⟨m, t, -, rfl⟩ hli
  have hfg : AddMonoid.FG (Fin r → ℤ) :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  let eG := (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
  have hIC := isIntegrallyClosed_supportedIn (vk := vk) (Fintype.card (CoordIndex r c d)) eG
    (productImage c d ⊤) (productImage_fg ⊤ AddMonoid.FG.fg_top) (mem_productImage_of_nsmul_mem ⊤ fun _ _ _ _ => trivial) (exists_add_mem_productImage ⊤ (by simp))
  have hphi := monomialEval_injective e _ y W hli
  have hth : Function.Injective
      ((embedAlgHom (k := k) (c := c) (d := d) (⊤ : AddSubmonoid (Fin r → ℤ))).restrictScalars vk.integer) :=
    fun a b h => mapDomain_injective (embedExponents_injective ⊤) h
  have : IsDomain (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :=
    Function.Injective.isDomain (monomialEval (k := k) e ⊤ y W).toRingHom hphi
  have e2 : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) ≃ₐ[vk.integer]
      supportedIn (vk := vk) (productImage c d (⊤ : AddSubmonoid (Fin r → ℤ))) :=
    (AlgEquiv.ofInjective _ hth).trans (Subalgebra.equivOfEq _ _ (range_embedAlgHom ⊤))
  have : IsIntegrallyClosed (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :=
    IsIntegrallyClosed.of_equiv e2.symm.toRingEquiv
  have : IsIntegrallyClosedIn (polytopeSubalgebra (vk := vk) c d t)
      (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) := by
    refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, ?_⟩, rfl⟩⟩
    refine Algebra.mem_iInf.2 fun s => (Subalgebra.mem_comap _ _ _).2 ?_
    refine mem_twistedNormUnitBall_of_isIntegral _ (fun a => toLex (eG a)) (toLex.injective.comp eG.injective) ?_ _
      (isIntegral_map_of_le_comap _ _ _ (iInf_le _ s) hx)
    intro a b; simp
  have : IsIntegrallyClosed (polytopeSubalgebra (vk := vk) c d t) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _
      (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)))
  rw [← map_polytopeSubalgebra_monomialEval e t y W]
  exact IsIntegrallyClosed.of_equiv
    ((polytopeSubalgebra (vk := vk) c d t).equivMapOfInjective ((monomialEval (k := k) e ⊤ y W).restrictScalars vk.integer) hphi).toRingEquiv

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
