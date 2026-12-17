import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.ChainSuprema
universe u v

section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p]
  {B : Type v} [CommRing B] [CharP B p] {I : Ideal B} {hI : I ^ 2 = ⊥} {f : K →+* B ⧸ I}
  {c : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.lift_agree_of_isChain (hc : IsChain (· ≤ ·) c) (i j : c) (x : K) (hi : x ∈ i.1.subfield) (hj : x ∈ j.1.subfield) :
    i.1.lift ⟨x, hi⟩ = j.1.lift ⟨x, hj⟩ := by
  rcases hc.total i.2 j.2 with h | h
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.lift_eq_of_le h x hi hj).symm
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.lift_eq_of_le h x hj hi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.directed_subfield (hc : IsChain (· ≤ ·) c) : Directed (· ≤ ·) (fun i : c => i.1.subfield) := by
  intro i j
  rcases hc.total i.2 j.2 with h | h
  · exact ⟨j, h.1, le_rfl⟩
  · exact ⟨i, le_rfl, h.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (x : K) :
    x ∈ (⨆ i : c, i.1.subfield) ↔ ∃ i : c, x ∈ i.1.subfield := by
  haveI := hne.to_subtype
  exact Subfield.mem_iSup_of_directed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.directed_subfield hc)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (y : (⨆ i : c, i.1.subfield : Subfield K)) : B :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne y).1 y.2).choose.1.lift ⟨y, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne y).1 y.2).choose_spec⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (y : (⨆ i : c, i.1.subfield : Subfield K)) (i : c)
    (hy : (y : K) ∈ i.1.subfield) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun hc hne y = i.1.lift ⟨y, hy⟩ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.lift_agree_of_isChain hc _ i y _ hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_common_of_isChain (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (y z : (⨆ i : c, i.1.subfield : Subfield K)) :
    ∃ k : c, (y : K) ∈ k.1.subfield ∧ (z : K) ∈ k.1.subfield := by
  obtain ⟨i, hi⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne y).1 y.2
  obtain ⟨j, hj⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne z).1 z.2
  obtain ⟨k, hik, hjk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.directed_subfield hc i j
  exact ⟨k, hik hi, hjk hj⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLift (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : (⨆ i : c, i.1.subfield : Subfield K) →+* B where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun hc hne
  map_one' := by
    obtain ⟨i0, hi0⟩ := hne
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc ⟨i0, hi0⟩ 1 ⟨i0, hi0⟩ (Subfield.one_mem _)]
    exact map_one _
  map_mul' y z := by
    obtain ⟨k, hy, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_common_of_isChain hc hne y z
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne (y * z) k (Subfield.mul_mem _ hy hz), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne y k hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne z k hz, ← map_mul]
    rfl
  map_zero' := by
    obtain ⟨i0, hi0⟩ := hne
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc ⟨i0, hi0⟩ 0 ⟨i0, hi0⟩ (Subfield.zero_mem _)]
    exact map_zero _
  map_add' y z := by
    obtain ⟨k, hy, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_common_of_isChain hc hne y z
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne (y + z) k (Subfield.add_mem _ hy hz), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne y k hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne z k hz, ← map_add]
    rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainSup (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f where
  subfield := ⨆ i : c, i.1.subfield
  pow_mem_subfield x := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne _).2 ⟨⟨hne.some, hne.some_mem⟩, hne.some.pow_mem_subfield x⟩
  lift := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLift hc hne
  lift_pow_char x := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun hc hne _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne _ ⟨hne.some, hne.some_mem⟩ (hne.some.pow_mem_subfield x)]
    exact hne.some.lift_pow_char x
  mk_lift y := by
    obtain ⟨i, hi⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mem_iSup_subfield_iff hc hne y).1 y.2
    show Ideal.Quotient.mk I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun hc hne y) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne y i hi]
    exact i.1.mk_lift ⟨y, hi⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.le_chainSup (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f) (ha : a ∈ c) : a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainSup hc hne :=
  ⟨le_iSup (fun i : c => i.1.subfield) ⟨a, ha⟩, fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainLiftFun_eq hc hne _ ⟨a, ha⟩ y.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_isMax_partialLift : ∃ m : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f, IsMax m := by
  haveI : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.basePartialLift p K I hI f⟩
  exact zorn_le_nonempty fun c hc hne => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.chainSup hc hne, fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.le_chainSup hc hne a ha⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.ChainSuprema
