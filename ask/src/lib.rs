// 外部の API を使う工程の試し。送って受け取るところだけを Sender に分け、引数で受け取る

pub trait Sender {
    fn send(&self, request: &Vec<u8>) -> Vec<u8>;
}

// JSON の文字列の中に置けるように、「"」「\」と改行の前に「\」を付ける
fn escape(text: &Vec<u8>) -> Vec<u8> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < text.len() {
        let c = text[i];
        if c == 34 {
            result.push(92);
            result.push(34);
        } else if c == 92 {
            result.push(92);
            result.push(92);
        } else if c == 10 {
            result.push(92);
            result.push(110);
        } else {
            result.push(c);
        }
        i += 1;
    }
    result
}

// 最初の改行の前まで
fn first_line(text: &Vec<u8>) -> Vec<u8> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if text[i] == 10 {
            return result;
        }
        result.push(text[i]);
        i += 1;
    }
    result
}

pub fn ask_model<S: Sender>(sender: &S, prompt: &Vec<u8>) -> Vec<u8> {
    let request = escape(prompt);
    let response = sender.send(&request);
    first_line(&response)
}
