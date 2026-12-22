module
public import TribonacciSpec

/-! The exact last distinguishing depth of three fixed prefixes, for every positive shift. -/
@[expose] public section
namespace Tribonacci.Growth
open Letter

def cut : ℕ → ℕ
  | 0 => 0
  | k+1 => cut k + weight k

def stem : ℕ → List Letter
  | 0 => []
  | k+1 => block k a ++ stem k

theorem stem_length (k : ℕ) : (stem k).length = cut k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stem,cut,ih,weight,Nat.add_comm]

theorem block_pos (k : ℕ) (x : Letter) : 0 < (block k x).length := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih =>
    have := ih a
    cases x <;> simp [block,subst] <;> omega

theorem cut_mono {k l : ℕ} (h : k ≤ l) : cut k ≤ cut l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cut]; omega

theorem cut_ge (k : ℕ) : k ≤ cut k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 < weight k := block_pos k a
    rw [cut]
    omega

theorem cut_pow (k : ℕ) : cut k < 2^k := by
  have bound (j : ℕ) (x : Letter) : (block j x).length ≤ 2^j := by
    induction j generalizing x with
    | zero => simp [block]
    | succ j ih =>
      have := ih a
      have := ih b
      have := ih c
      cases x <;> simp [block,subst,Nat.pow_succ] <;> omega
  induction k with
  | zero => decide
  | succ k ih =>
    have := bound k a
    rw [cut,weight,Nat.pow_succ]
    omega

theorem spell_at (k : ℕ) (x : Letter) (i : ℕ) (hi : i < (block k x).length) :
    ∃ w, List.length w = k ∧ legal x w = true ∧ value w = i := by
  induction k generalizing i x with
  | zero =>
    simp [block] at hi
    exact ⟨[],rfl,rfl,by simp [value,hi]⟩
  | succ k ih =>
    by_cases lt : i < weight k
    · obtain ⟨w,len,h,v⟩ := ih a i lt
      exact ⟨false::w,congrArg Nat.succ len,h,by simp [value,v]⟩
    unfold weight at lt
    cases x with
    | c => simp [block,subst] at hi; omega
    | a =>
      simp [block,subst] at hi
      obtain ⟨w,len,h,v⟩ := ih b (i - weight k) (by unfold weight; omega)
      refine ⟨true::w,congrArg Nat.succ len,h,?_⟩
      simp [value,len,v,weight]
      omega
    | b =>
      simp [block,subst] at hi
      obtain ⟨w,len,h,v⟩ := ih c (i - weight k) (by unfold weight; omega)
      refine ⟨true::w,congrArg Nat.succ len,h,?_⟩
      simp [value,len,v,weight]
      omega

theorem spell (k i : ℕ) (hi : i < weight k) :
    ∃ w, List.length w = k ∧ legal a w = true ∧ value w = i :=
  spell_at k a i hi

theorem in_block (w : List Bool) (x : Letter) (h : legal x w = true) :
    value w < (block w.length x).length := by
  induction w generalizing x with
  | nil => simp [block,value]
  | cons bit w ih =>
    cases bit with
    | false =>
      have := ih a h
      cases x <;> simp [block,subst,value] <;> omega
    | true =>
      cases x with
      | c => contradiction
      | b => simpa [block,subst,value,weight] using ih c h
      | a => simpa [block,subst,value,weight] using ih b h

def rotate : Letter → Letter | a => b | b => c | c => a

def turn : ℕ → Letter → Letter
  | 0, x => x
  | k+1, x => turn k (rotate x)

theorem turn_inj (k : ℕ) : Function.Injective (turn k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    have e : rotate x = rotate y := ih h
    cases x <;> cases y <;> simp_all [rotate]

def pair : Letter → List Letter | a => [a,b] | b => [b,a] | c => [c,a]

theorem next_pair (x : Letter) :
    a :: pair (rotate x) <+: (pair x).flatMap subst := by
  cases x <;> decide

theorem expand_prefix (k : ℕ) {s t : List Letter} (p : s <+: t) :
    s.flatMap (block k) <+: t.flatMap (block k) := by
  obtain ⟨z,rfl⟩ := p
  exact ⟨z.flatMap (block k),by simp⟩

theorem put {s t : List Letter} (w : List Letter) (h : s <+: t) :
    w ++ s <+: w ++ t := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,by simp⟩

theorem first_diff (k : ℕ) (x : Letter) :
    stem k ++ [turn k x] <+: (pair x).flatMap (block k) := by
  induction k generalizing x with
  | zero => cases x <;> decide
  | succ k ih =>
    rw [stem,turn,List.append_assoc]
    refine (put _ (ih (rotate x))).trans ?_
    simpa only [List.flatMap_cons,List.flatMap_assoc,block] using
      expand_prefix k (next_pair x)

def access : Letter → List Bool
  | a => [true,true,false]
  | b => []
  | c => [true,false]

def before : Letter → List Letter
  | a => [a,b,a,c,a,b]
  | b => []
  | c => [a,b]

theorem access_prefix (x : Letter) : before x ++ a :: pair x <+: block 4 a := by
  cases x <;> decide

theorem access_value (x : Letter) (u : List Bool) :
    value (access x ++ u) = ((before x).flatMap (block u.length)).length + value u := by
  cases x <;> simp [access,before,value,weight,block,subst]; omega

theorem access_legal (x : Letter) (u : List Bool) :
    legal a (access x ++ u) = legal a u := by cases x <;> rfl

theorem grow (k : ℕ) : k+1 ≤ (block k a).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := block_pos k b
    simp [block,subst]
    omega

theorem prefix_depth {k l : ℕ} (h : k ≤ l) : block k a <+: block l a := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step h ih => apply ih.trans; simp [block, subst]

theorem stable {i k : ℕ} (hi : i < (block k a).length) :
    letterAt i = (block k a)[i]? := by
  unfold letterAt
  rcases le_total k (i+1) with h|h
  · obtain ⟨z,e⟩ := prefix_depth h
    rw [← e,List.getElem?_append_left hi]
  obtain ⟨z,e⟩ := prefix_depth h
  rw [← e,List.getElem?_append_left (show i < (block (i+1) a).length from by have := grow (i+1); omega)]

theorem expand_depth (k d : ℕ) (x : Letter) :
    (block d x).flatMap (block k) = block (k+d) x := by
  induction d generalizing x with
  | zero => simp [block]
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases x <;> simp [block,subst,ih]

theorem address (k : ℕ) (x : Letter) :
    (before x).flatMap (block k) ++ (stem (k+1) ++ [turn k x]) <+: block (k+4) a := by
  rw [← expand_depth,stem,List.append_assoc]
  refine (put _ (put (block k a) (first_diff k x))).trans ?_
  simpa only [List.flatMap_append,List.flatMap_cons] using expand_prefix k (access_prefix x)

theorem read_at (k i : ℕ) (x : Letter) (h : i ≤ cut (k+1)) :
    letterAt (((before x).flatMap (block k)).length + i) =
      (stem (k+1) ++ [turn k x])[i]? := by
  have p := address k x
  have lt : i < (stem (k+1) ++ [turn k x]).length := by simp [stem_length]; omega
  have bd := p.length_le
  rw [List.length_append] at bd
  rw [stable (k := k+4) (by omega)]
  obtain ⟨z,e⟩ := p
  rw [← e,List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem last_split (s k : ℕ) (lo : cut k < s) (hi : s ≤ cut (k+1)) :
    ∃ u : List Bool, u.length = k ∧
      Function.Injective (fun x => shiftedBy s (access x ++ u)) ∧
      ∀ v : List Bool, u.length < v.length → ∀ x y,
        shiftedBy s (access x ++ v) = shiftedBy s (access y ++ v) := by
  obtain ⟨u,rfl,leg,hu⟩ := spell k (cut (k+1) - s) (by rw [cut] at hi ⊢; omega)
  refine ⟨u,rfl,?_,?_⟩
  · have eq (x : Letter) : shiftedBy s (access x ++ u) = some (turn u.length x) := by
      rw [shiftedBy,access_legal,ite_eq_left leg,access_value,Nat.add_assoc,hu,
        Nat.sub_add_cancel hi,read_at _ _ _ le_rfl,
        List.getElem?_append_right (by rw [stem_length]),stem_length,Nat.sub_self]
      rfl
    intro x y h
    simp only [eq,Option.some.injEq] at h
    exact turn_inj _ h
  intro v hv x y
  simp only [shiftedBy,access_legal]
  by_cases valid : legal a v = true
  · have dv : value v < weight v.length := in_block v a valid
    have slack : cut (u.length+1) ≤ cut v.length := cut_mono hv
    have bound : value v + s < cut (v.length+1) := by rw [cut]; omega
    rw [ite_eq_left valid,ite_eq_left valid,access_value,access_value,Nat.add_assoc,Nat.add_assoc,
      read_at _ _ _ bound.le,read_at _ _ _ bound.le,
      List.getElem?_append_left (by rw [stem_length]; exact bound),
      List.getElem?_append_left (by rw [stem_length]; exact bound)]
  rw [ite_eq_right valid,ite_eq_right valid]

end Tribonacci.Growth
