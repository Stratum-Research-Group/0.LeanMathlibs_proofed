import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p] {ι : Type} [Fintype ι] [DecidableEq ι]
  {k : Type u} [Field k] [Algebra k F]

def HasPBasisComponentsIn (p : ℕ) (t : ι → F) (B : Subalgebra k F) (x : F) : Prop :=
  ∃ a : (ι → Fin p) → F, (∀ I, a I ∈ B) ∧ x = ∑ I, pMonomial p t I * a I ^ p

variable (t : ι → F) (B : Subalgebra k F)

theorem hasPBasisComponentsIn_zero : HasPBasisComponentsIn p t B 0 :=
  ⟨0, fun _ => B.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

theorem hasPBasisComponentsIn_add {x y : F} (hx : HasPBasisComponentsIn p t B x) (hy : HasPBasisComponentsIn p t B y) : HasPBasisComponentsIn p t B (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, fun I => B.add_mem (ha I) (hb I), ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem hasPBasisComponentsIn_mul_pow {x c : F} (hx : HasPBasisComponentsIn p t B x) (hc : c ∈ B) : HasPBasisComponentsIn p t B (x * c ^ p) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => B.mul_mem (ha I) hc, ?_⟩
  simp only [Finset.sum_mul, mul_pow, mul_assoc]

theorem hasPBasisComponentsIn_sum {κ : Type*} (s : Finset κ) (f : κ → F) (h : ∀ i ∈ s, HasPBasisComponentsIn p t B (f i)) :
    HasPBasisComponentsIn p t B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPBasisComponentsIn_zero t B
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasPBasisComponentsIn_add t B (h i (Finset.mem_insert_self _ _)) (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

theorem hasPBasisComponentsIn_prod_pow (ht : ∀ i, t i ∈ B) (e : ι → ℕ) : HasPBasisComponentsIn p t B (∏ i, t i ^ e i) := by
  have hp0 := hp.out.pos
  let r : ι → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp0⟩
  let c : F := ∏ i, t i ^ (e i / p)
  have hc : c ∈ B := Subalgebra.prod_mem _ fun i _ => B.pow_mem (ht i) _
  refine ⟨fun I => if I = r then c else 0, fun I => by dsimp only; split_ifs <;> simp [hc], ?_⟩
  simp only [ite_pow, zero_pow hp.out.ne_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold pMonomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.mod_add_div']

theorem hasPBasisComponentsIn_mul (ht : ∀ i, t i ∈ B) {x y : F} (hx : HasPBasisComponentsIn p t B x) (hy : HasPBasisComponentsIn p t B y) :
    HasPBasisComponentsIn p t B (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine hasPBasisComponentsIn_sum t B _ _ fun I _ => hasPBasisComponentsIn_sum t B _ _ fun J _ => ?_
  have e1 : pMonomial p t I * a I ^ p * (pMonomial p t J * b J ^ p) = (∏ i, t i ^ ((I i : ℕ) + J i)) * (a I * b J) ^ p := by
    unfold pMonomial
    simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  rw [e1]
  exact hasPBasisComponentsIn_mul_pow t B (hasPBasisComponentsIn_prod_pow t B ht _) (B.mul_mem (ha I) (hb J))

omit [DecidableEq ι] in
theorem eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent [DecidableEq ι] {t : ι → F} (hI : IsPIndependent p t) (a b : (ι → Fin p) → F)
    (h : ∑ I, pMonomial p t I * a I ^ p = ∑ I, pMonomial p t I * b I ^ p) : a = b := by
  funext I
  refine sub_eq_zero.mp (hI (a - b) ?_ I)
  simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, h, sub_self]

end

theorem exists_finset_eq_sum_smul_of_fg_top {R M : Type u} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (h : (⊤ : Submodule R M).FG) : ∃ s : Finset M, ∀ c : M, ∃ f : M → R, c = ∑ i ∈ s, f i • i := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun c => ?_⟩
  rw [Submodule.eq_top_iff'] at hs
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hs c)
  exact ⟨f, hf.symm⟩

theorem exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] (hk : IsFrobeniusFinite p k) :
    ∃ s : Finset k, ∀ c : k, ∃ f : k → k, c = ∑ i ∈ s, f i ^ p * i := by
  obtain ⟨h⟩ := hk
  obtain ⟨s, hs⟩ := @exists_finset_eq_sum_smul_of_fg_top k k _ _ ((frobenius k p).toAlgebra).toModule h
  refine ⟨s, fun c => ?_⟩
  obtain ⟨f, hf⟩ := hs c
  exact ⟨f, hf⟩

theorem existsFGPBasisSubalgebraBetween {p : ℕ} [hp : Fact p.Prime] : ExistsFGPBasisSubalgebraBetween.{u} p := by
  classical
  unfold ExistsFGPBasisSubalgebraBetween
  intro k F _ _ _ _ _ ι _ _ t A S j hk hA hI ht _hL hjA hj0 hcond hAS hS
  have hp2 : 2 ≤ p := hp.out.two_le
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let Q : Submodule A F :=
    { carrier := {x | x ∈ S ∧ j ^ 3 * x ∈ A}
      add_mem' := fun {x y} hx hy => ⟨S.add_mem hx.1 hy.1, by rw [mul_add]; exact A.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨S.zero_mem, by simp⟩
      smul_mem' := fun c x hx => by
        change (c : F) * x ∈ S ∧ j ^ 3 * ((c : F) * x) ∈ A
        refine ⟨S.mul_mem (hAS c.2) hx.1, ?_⟩
        rw [mul_left_comm]
        exact A.mul_mem c.2 hx.2 }
  have hmemQ : ∀ x, x ∈ Q ↔ x ∈ S ∧ j ^ 3 * x ∈ A := fun x => Iff.rfl
  have hQle : Q ≤ Submodule.span A {(j ^ 3)⁻¹} := by
    intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨j ^ 3 * x, ((hmemQ x).mp hx).2⟩, ?_⟩
    change j ^ 3 * x * (j ^ 3)⁻¹ = x
    field_simp
  have : IsNoetherian A (Submodule.span A {(j ^ 3)⁻¹}) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton _)
  obtain ⟨G, hG⟩ := Submodule.FG.of_le_of_isNoetherian hQle
  obtain ⟨sA, hsA⟩ := hA
  obtain ⟨sk, hsk⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hk
  let A' : Subalgebra k F := Algebra.adjoin k ((sA : Set F) ∪ (G : Set F))
  have hAA' : A ≤ A' := hsA ▸ Algebra.adjoin_mono Set.subset_union_left
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => hG ▸ Submodule.subset_span hg
  have hsAA : ∀ x ∈ sA, x ∈ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  have hQA' : ∀ x ∈ Q, x ∈ A' := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr hy)
    | zero => exact A'.zero_mem
    | add y z _ _ hy hz => exact A'.add_mem hy hz
    | smul c y _ hy =>
      change (c : F) * y ∈ A'
      exact A'.mul_mem (hAA' c.2) hy
  have hAQ : ∀ a ∈ A, a ∈ Q := fun a ha => ⟨hAS ha, A.mul_mem (A.pow_mem hjA 3) ha⟩
  let Aj : Subalgebra k F :=
    { carrier := {x | ∃ r : ℕ, j ^ r * x ∈ A}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r + s, ?_⟩
        have := A.mul_mem hr hs
        convert this using 1
        ring
      add_mem' := fun {x y} hx hy => by
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r + s, ?_⟩
        have := A.add_mem (A.mul_mem (A.pow_mem hjA s) hr) (A.mul_mem (A.pow_mem hjA r) hs)
        convert this using 1
        ring
      one_mem' := ⟨0, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c => ⟨0, by simp⟩ }
  have hA'Aj : A' ≤ Aj := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact ⟨0, by simpa using hsAA x hx⟩
    · exact ⟨3, ((hmemQ x).mp (hGQ x hx)).2⟩
  have hA'S : A' ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hAS (hsAA x hx)
    · exact ((hmemQ x).mp (hGQ x hx)).1
  have hQcomp : ∀ x ∈ Q, HasPBasisComponentsIn p t A' x := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := (hmemQ x).mp hx
    obtain ⟨a, haS, hxa⟩ := hS x hxS
    refine ⟨a, fun I => hQA' _ ⟨haS I, ?_⟩, hxa⟩
    have hy : j ^ (2 * p - 3) * (j ^ 3 * x) ∈ A := A.mul_mem (A.pow_mem hjA _) hxA
    obtain ⟨b, hbA, hb⟩ := hcond _ hy
    have e1 : j ^ p * (j ^ (2 * p - 3) * (j ^ 3 * x)) = ∑ I, pMonomial p t I * (j ^ 3 * a I) ^ p := by
      have : j ^ p * (j ^ (2 * p - 3) * (j ^ 3 * x)) = (j ^ 3) ^ p * x := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_mul]
        congr 2
        omega
      rw [this, hxa, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      ring
    have := eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI _ _ (e1.symm.trans hb)
    rw [congrFun this I]
    exact hbA I
  let T : Subalgebra k F :=
    { carrier := {x | HasPBasisComponentsIn p t A' x}
      mul_mem' := fun {x y} hx hy => hasPBasisComponentsIn_mul t A' (fun i => hAA' (ht i)) hx hy
      add_mem' := fun {x y} hx hy => hasPBasisComponentsIn_add t A' hx hy
      one_mem' := by simpa using hasPBasisComponentsIn_prod_pow t A' (fun i => hAA' (ht i)) 0
      zero_mem' := hasPBasisComponentsIn_zero t A'
      algebraMap_mem' := fun c => by
        obtain ⟨f, hf⟩ := hsk c
        change HasPBasisComponentsIn p t A' (algebraMap k F c)
        rw [hf, map_sum]
        refine hasPBasisComponentsIn_sum t A' _ _ fun i hi => ?_
        rw [map_mul, map_pow, mul_comm]
        exact hasPBasisComponentsIn_mul_pow t A' (hQcomp _ (hAQ _ (A.algebraMap_mem i))) (A'.algebraMap_mem _) }
  have hA'T : A' ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hQcomp x (hAQ x (hsAA x hx))
    · exact hQcomp x (hGQ x hx)
  refine ⟨A', ⟨sA ∪ G, by rw [Finset.coe_union]⟩, hAA', hA'S, fun x hx => hA'Aj hx, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hA'T hx
  exact ⟨a, ha, hxa⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
