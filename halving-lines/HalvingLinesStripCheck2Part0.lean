module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk0 : stripCertificateChunkCheck30 2 stripCertificate2 0 = true := by
  decide +kernel

theorem stripCertificate2_chunk1 : stripCertificateChunkCheck30 2 stripCertificate2 256 = true := by
  decide +kernel

theorem stripCertificate2_chunk2 : stripCertificateChunkCheck30 2 stripCertificate2 512 = true := by
  decide +kernel

theorem stripCertificate2_chunk3 : stripCertificateChunkCheck30 2 stripCertificate2 768 = true := by
  decide +kernel

theorem stripCertificate2_chunk4 : stripCertificateChunkCheck30 2 stripCertificate2 1024 = true := by
  decide +kernel

theorem stripCertificate2_chunk5 : stripCertificateChunkCheck30 2 stripCertificate2 1280 = true := by
  decide +kernel

theorem stripCertificate2_chunk6 : stripCertificateChunkCheck30 2 stripCertificate2 1536 = true := by
  decide +kernel

theorem stripCertificate2_chunk7 : stripCertificateChunkCheck30 2 stripCertificate2 1792 = true := by
  decide +kernel

end HalvingLines
